import Target
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic

namespace SylowTwoA6

open Equiv Subgroup
open scoped Pointwise
set_option maxRecDepth 4096

abbrev A6 := alternatingGroup (Fin 6)

private theorem size : Nat.card A6 = 360 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private def a : A6 :=
  ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5, by
    rw [Perm.mem_alternatingGroup]
    decide⟩

private def b2 : A6 :=
  ⟨swap 0 1 * swap 2 4 * swap 4 3 * swap 3 5, by
    rw [Perm.mem_alternatingGroup]
    decide⟩

private def b3 : A6 := ⟨swap 3 4 * swap 4 5, by
  rw [Perm.mem_alternatingGroup]
  decide⟩

private def b5 : A6 := ⟨swap 1 4 * swap 4 5 * swap 5 3 * swap 3 2, by
  rw [Perm.mem_alternatingGroup]
  decide⟩

private theorem primeOrder {p : ℕ} (prime : p.Prime) (x : A6)
    (power : x ^ p = 1) (ne : x ≠ 1) : orderOf x = p :=
  (prime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one power)).resolve_left
    (fun eq => ne (orderOf_eq_one_iff.mp eq))

private theorem orderFour (x : A6) (power : x ^ 4 = 1) (noSquare : x ^ 2 ≠ 1) :
    orderOf x = 4 := by
  have divides : orderOf x ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one power
  obtain ⟨e, he, eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp divides
  have bound : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases bound with rfl | rfl | rfl
  · exact (noSquare (orderOf_dvd_iff_pow_eq_one.mp (eq ▸ (by decide : 1 ∣ 2)))).elim
  · exact (noSquare (orderOf_dvd_iff_pow_eq_one.mp (eq ▸ (by decide : 2 ∣ 2)))).elim
  · exact eq

private theorem in_sylow_of_order_power {p k : ℕ} [Fact p.Prime] (x : A6)
    (order : orderOf x = p ^ k) : ∃ P : Sylow p A6, x ∈ (P : Subgroup A6) := by
  have group : IsPGroup p (zpowers x) := IsPGroup.of_card ((Nat.card_zpowers x).trans order)
  obtain ⟨P, contains⟩ := group.exists_le_sylow
  exact ⟨P, contains (mem_zpowers x)⟩

private theorem order_dvd_of_mem (H : Subgroup A6) {x : A6} (h : x ∈ H) :
    orderOf x ∣ Nat.card H := by
  let y : H := ⟨x, h⟩
  exact (orderOf_injective H.subtype H.subtype_injective y) ▸ orderOf_dvd_natCard y

private theorem top_of_large (H : Subgroup A6) (large : 120 ≤ Nat.card H) : H = ⊤ := by
  have : IsSimpleGroup A6 := alternatingGroup.isSimpleGroup (by simp)
  by_contra less
  have core : H.normalCore = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right
      (fun top => less (top_unique (top ▸ H.normalCore_le)))
  have indexTimes := H.card_mul_index
  rw [size] at indexTimes
  have scaled := Nat.mul_le_mul_right H.index large
  rw [indexTimes] at scaled
  have indexBound : H.index ≤ 3 := by omega
  have big := H.index_normalCore_le_factorial_index
  rw [core, Subgroup.index_bot, size] at big
  have factorialBound : H.index.factorial ≤ Nat.factorial 3 := Nat.factorial_le indexBound
  have bad := big.trans factorialBound
  norm_num at bad

private theorem enough (H : Subgroup A6) (eight : 8 ∣ Nat.card H)
    (three : 3 ∣ Nat.card H) (five : 5 ∣ Nat.card H) : H = ⊤ := by
  have d := Nat.lcm_dvd (Nat.lcm_dvd eight three) five
  exact top_of_large H (Nat.le_of_dvd Nat.card_pos (show 120 ∣ Nat.card H from d))

/-- Every allowable partner prime works for the explicit Sylow two-subgroup of A6. -/
theorem sylow_two_case (q : ℕ) (prime : q.Prime) (divides : q ∣ Nat.card A6) :
    ∃ (P : Sylow 2 A6) (Q : Sylow q A6), (P : Subgroup A6) ⊔ (Q : Subgroup A6) = ⊤ := by
  rw [size] at divides
  have allowed : ∀ n : Fin 361, n.val.Prime → n.val ∣ 360 →
      n.val = 2 ∨ n.val = 3 ∨ n.val = 5 := by decide +kernel
  have cases : q = 2 ∨ q = 3 ∨ q = 5 :=
    allowed ⟨q, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) divides)⟩ prime divides
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨P, aIn⟩ := in_sylow_of_order_power (p := 2) (k := 2) a
    (orderFour a (by decide) (by decide))
  have eight : 8 ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card (n := 3) (by rw [size]; decide)
  rcases cases with rfl | rfl | rfl
  · obtain ⟨Q, bIn⟩ := in_sylow_of_order_power (p := 2) (k := 2) b2
      (orderFour b2 (by decide) (by decide))
    let H := (P : Subgroup A6) ⊔ (Q : Subgroup A6)
    have va : a ∈ H := (show (P : Subgroup A6) ≤ H from le_sup_left) aIn
    have vb : b2 ∈ H := (show (Q : Subgroup A6) ≤ H from le_sup_right) bIn
    refine ⟨P, Q, enough H (eight.trans (card_dvd_of_le le_sup_left)) ?_ ?_⟩
    · have eq := primeOrder (by decide : Nat.Prime 3) (a ^ 2 * b2) (by decide) (by decide)
      exact eq ▸ order_dvd_of_mem H (H.mul_mem (H.pow_mem va 2) vb)
    · have eq := primeOrder (by decide : Nat.Prime 5) (a * b2) (by decide) (by decide)
      exact eq ▸ order_dvd_of_mem H (H.mul_mem va vb)
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have orderB := primeOrder (by decide : Nat.Prime 3) b3 (by decide) (by decide)
    obtain ⟨Q, bIn⟩ := in_sylow_of_order_power (p := 3) (k := 1) b3 (by simpa using orderB)
    let H := (P : Subgroup A6) ⊔ (Q : Subgroup A6)
    have va : a ∈ H := (show (P : Subgroup A6) ≤ H from le_sup_left) aIn
    have vb : b3 ∈ H := (show (Q : Subgroup A6) ≤ H from le_sup_right) bIn
    refine ⟨P, Q, enough H (eight.trans (card_dvd_of_le le_sup_left)) ?_ ?_⟩
    · exact orderB ▸ order_dvd_of_mem H vb
    · have eq := primeOrder (by decide : Nat.Prime 5) (a * b3) (by decide) (by decide)
      exact eq ▸ order_dvd_of_mem H (H.mul_mem va vb)
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have orderB := primeOrder (by decide : Nat.Prime 5) b5 (by decide) (by decide)
    obtain ⟨Q, bIn⟩ := in_sylow_of_order_power (p := 5) (k := 1) b5 (by simpa using orderB)
    let H := (P : Subgroup A6) ⊔ (Q : Subgroup A6)
    have va : a ∈ H := (show (P : Subgroup A6) ≤ H from le_sup_left) aIn
    have vb : b5 ∈ H := (show (Q : Subgroup A6) ≤ H from le_sup_right) bIn
    refine ⟨P, Q, enough H (eight.trans (card_dvd_of_le le_sup_left)) ?_ ?_⟩
    · have eq := primeOrder (by decide : Nat.Prime 3) (a * b5) (by decide) (by decide)
      exact eq ▸ order_dvd_of_mem H (H.mul_mem va vb)
    · exact orderB ▸ order_dvd_of_mem H vb

theorem symmetric_case (p q : ℕ) (pp : p.Prime) (qp : q.Prime)
    (pd : p ∣ Nat.card A6) (qd : q ∣ Nat.card A6) (even : p = 2 ∨ q = 2) :
    ∃ (P : Sylow p A6) (Q : Sylow q A6), (P : Subgroup A6) ⊔ (Q : Subgroup A6) = ⊤ := by
  rcases even with rfl | rfl
  · exact sylow_two_case q qp qd
  · obtain ⟨Q, P, generates⟩ := sylow_two_case p pp pd
    exact ⟨P, Q, by rw [sup_comm] ; exact generates⟩

/-- The first Sylow subgroup may be prescribed before choosing its partner. -/
theorem fixed_sylow_two_case (P : Sylow 2 A6) (q : ℕ) (prime : q.Prime)
    (divides : q ∣ Nat.card A6) :
    ∃ Q : Sylow q A6, (P : Subgroup A6) ⊔ (Q : Subgroup A6) = ⊤ := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨P₀, Q₀, generates⟩ := sylow_two_case q prime divides
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A6 P₀ P
  refine ⟨g • Q₀, ?_⟩
  rw [← hg]
  let conjugation := (MulAut.conj g).toMonoidHom
  change (P₀ : Subgroup A6).map conjugation ⊔ (Q₀ : Subgroup A6).map conjugation = ⊤
  rw [← Subgroup.map_sup, generates,
    Subgroup.map_top_of_surjective conjugation (MulAut.conj g).surjective]

end SylowTwoA6

#print axioms SylowTwoA6.symmetric_case
#print axioms SylowTwoA6.fixed_sylow_two_case
