import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ Nat.card G → q ∣ Nat.card G →
      (p = 2 ∨ q = 2) →
      ∃ (P : Sylow p G) (Q : Sylow q G), (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤