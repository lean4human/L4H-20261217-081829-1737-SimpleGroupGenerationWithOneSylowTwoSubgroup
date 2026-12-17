# Generating a finite nonabelian simple group by a Sylow two-subgroup and another Sylow subgroup

## Original statement

Let $G$ be a finite nonabelian simple group and let $p,q$ be primes dividing $|G|$. If $p=2$ or $q=2$, there exist a Sylow $p$-subgroup $P$ and a Sylow $q$-subgroup $Q$ with $\langle P,Q\rangle=G$.

## Source or original work

The Formal Conjectures authors cite Corollary 2 of Burness and Guralnick. It combines their Lie type result with work of Breuer and Guralnick on alternating and sporadic groups.

## Definitions and assumptions

Both primes divide the group order. At least one is two, and both may be two. Nonabelian means that some two elements fail to commute. The subgroups are chosen existentially.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Formal Conjectures, Kourovka Problem 21.25

https://raw.githubusercontent.com/google-deepmind/formal-conjectures/a7330d26342d285f7250d2f346ba1ecd394d9053/FormalConjectures/Kourovka/21_25.lean

File SHA-256: 6340b2991a1c4582a62eba91bd1d9b619d5e08c4c13ea01a929caf0e7a30e8c7

Formal Conjectures, Kourovka 21.25, nonabelian case with the prime two at lines 43 to 44

The answer is "yes" for nonabelian $G$ when one of the two primes is $2$. This follows from [BG22]
combined with work of Breuer and Guralnick, as the abstract of [BG22] says.
