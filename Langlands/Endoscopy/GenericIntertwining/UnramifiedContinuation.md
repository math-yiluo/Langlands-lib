# Meromorphic continuation of the same-Levi integrals along unramified twists

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, §IV.1, pp. 277–278:

- the compact picture: identifying `I_P^G(π ⊗ χ)` with a space of functions on `K` that does
  not depend on `χ`. In this picture an operator family `A(π ⊗ χ)` is *rational* if there is
  a polynomial `b` on the torus `X(M)` of unramified characters such that, for every `f`,
  `b(χ) A(π ⊗ χ) f = ∑ bᵢ(χ) fᵢ` with polynomials `bᵢ` and fixed `fᵢ`;
- the operator `J_{P'|P}(π)` "defined by convergent integrals":
  `(J_{P'|P}(π) f)(g) = ∫_{U ∩ U' \ U'} f(u' g) du'`. The integral is weak: for every smooth
  vector `v̌` of the contragredient, `∫ ⟨f(u'g), v̌⟩ du'` converges absolutely and equals
  `⟨v, v̌⟩`;
- Théorème IV.1.1: for `π` of finite length, `J_{P'|P}(π ⊗ χ)` is defined by convergent
  integrals on a cone `⟨Re χ, α̌⟩ > R` (`α ∈ Σ(P) ∩ Σ(P̄')`), and is rational there.

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82, uses these operators, for
`π_λ` and `P, P'` in `P(M)`, as the input of the normalized operators (2.3.8).

## Contents

`HasUnramifiedContinuation std i π H q : Prop`, for

- a family `std : ι → Parabolic G` of standard parabolic decompositions of a locally compact
  non-archimedean group `G` and an index `i`, with `M = (std i).M`;
- a representation `π : Representation ℂ M V`;
- a homomorphism `H : M →* Multiplicative (κ → ℤ)` (`κ` finite) and a real number `q`, which
  give the twists `unramifiedTwist π H q s = π ⊗ q^{-⟨s, H(·)⟩}` for `s : κ → ℂ` (module
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist`).

Write `S = parabolicsWithLevi std M`, the set `P(M)` (module
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`). The predicate asserts the
following. Let `K` be a compact open subgroup with `G = Q.P K` for every `Q` in `S`. Let
`μ Q Q'` be Borel measures on the quotients `WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}`
that, for `Q, Q'` in `S`, are nonzero, finite on compact sets and invariant under right
translation by `N_{Q'}`. Then there are same-Levi families `J s` for the twists such that

1. `SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J`: Waldspurger's rationality in
   the compact picture of `K`, with the polynomials on `X(M)` replaced by entire functions of
   `s`;
2. `SameLeviFamily.RealizesOn S (unramifiedTwist π H q) μ J`: for `Q, Q'` in `S`, on a
   nonempty open set of parameters, `J s Q Q'` is the same-Levi integral over
   `(N_Q ∩ N_{Q'}) \ N_{Q'}` for `μ Q Q'`, in the weak sense of
   `LeviParabolic.Realizes` (module `Langlands.Endoscopy.GenericIntertwining.SameLevi`).

Both predicates are defined in `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`.

## Conventions

- The measures are part of the input, not of the conclusion. Invariant measures on
  `(N_Q ∩ N_{Q'}) \ N_{Q'}` are unique up to a positive scalar, so `J` scales with `μ`.
  Arthur's normalization of the measures enters only where the operators are compared, not
  here.
- The compact subgroup `K` is any compact open subgroup with `G = Q.P K` on `S`, not only a
  special maximal compact subgroup. A family flat for one such subgroup is, on the other,
  a finite combination of flat families with coefficients that are polynomial in
  `q^{±s}`. So rationality for one such subgroup gives it for all, with the same
  denominator.
- The quantifier order is `∀ K, ∀ μ, ∃ J`. On the open set where the integrals converge,
  the family `J` is determined by `μ`.
