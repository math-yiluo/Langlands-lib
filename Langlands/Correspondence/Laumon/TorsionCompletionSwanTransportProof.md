# Transport of the torsion Swan conductor between places above a point

This module proves `TorsionCompletionSwanTransportStatement`, stated in
[`TorsionCompletionSwanTransport`](TorsionCompletionSwanTransport.md): let `k` be a finite field,
`X` a curve over `k` (smooth of relative dimension one, locally of finite type, separated and
quasi-compact, with `X.left` integral), `z` a closed point of `X` and `c`, `c'` two completion
choices at `z`. Then some completion datum `D` at the place `(c'.W, c'.Q)` of `c'` satisfies
`torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum` for every nonempty open
`U ⊆ X`, every field `Λ` and every étale sheaf `F` of `Λ`-modules on `U`.

Mathematically, the places of `K(X)^sep` above `z` are permuted transitively by
`Gal(K(X)^sep / K(X))` (Serre, *Local Fields*, I §7, Proposition 19, p. 20, in the limit over
finite Galois subextensions), and transporting the completion datum of `c` along an element `τ`
carrying the place of `c` to that of `c'` does not change the Swan conductor, since the local
Galois modules at the two places are conjugate by `τ`.

The values compared are the Lean real numbers `torsionCompletionSwan Λ F D`, defined for every
field `Λ` and every étale sheaf `F` with the conventions recalled in
[`TorsionBoundaryConjugation`](TorsionBoundaryConjugation.md): the integrand
`Real.logb (Nat.card Λ) (Nat.card M / Nat.card M^{G^v})` is `0` when `Λ` or the local Galois
module `M` is infinite, and the Bochner integral is `0` when the integrand is not integrable. The
equality holds for all of these values, with the quantifiers of the statement: `D` is chosen
from `c` and `c'` alone, before `U`, `Λ` and `F`. In the classical case, `Λ` a finite field of
characteristic different from that of `k`, `F` a finite locally constant sheaf, and the Galois
isomorphism the one furnished by a completion datum, these values are the Swan conductors of
Raynaud 1965 (§1, p. 130; §2, p. 131), and the statement says that the Swan conductor of `F` at
`z` can be computed at any place of `K(X)^sep` above `z`.

## Statements

- `PlaceCompletionDatum.torsionCompletionSwan_transport`: let `D` be a completion datum at a
  place `Q` (for the open `W`), `τ ∈ Gal(K(C)^sep / K(C))` with `τ x ∈ K_{Q'} ↔ x ∈ K_Q` for all
  `x`, and suppose the valuation `v ∘ D.ι ∘ τ⁻¹` is at most one on the integral closure of
  `Γ(C, W')` and less than one exactly on `Q'` (the hypotheses of `PlaceCompletionDatum.transport`
  in [`CompletionSwanTransport`](CompletionSwanTransport.md)). Then for every nonempty open `U`,
  field `Λ` and étale sheaf `F` of `Λ`-modules on `U`,
  `torsionCompletionSwan Λ F (D.transport τ hτ hint) = torsionCompletionSwan Λ F D`.
- `torsionCompletionSwanTransport : TorsionCompletionSwanTransportStatement.{u}`.

## Proofs

- `PlaceCompletionDatum.torsionCompletionSwan_transport`: the transported datum has residue
  field `D.κ` and Galois isomorphism `D.φ` followed by `decompositionConj τ hτ`, which sends `σ`
  to `x ↦ τ(σ(τ⁻¹ x))`. So `torsionCompletionSwan` of the transported datum is
  `torsionBoundarySwan Λ Q' F D.κ φ'` with `φ'(g)(τ x) = τ(D.φ(g)(x))`, and
  `torsionBoundarySwan_conj` (in [`TorsionBoundaryConjugation`](TorsionBoundaryConjugation.md))
  identifies it with `torsionBoundarySwan Λ Q F D.κ D.φ = torsionCompletionSwan Λ F D`.
- `torsionCompletionSwanTransport`: `Γ(X, c.W)` is a Dedekind domain
  (`isDedekindDomain_of_isAffineOpen_of_smooth`) and the prime of the closed point `z` in it is
  nonzero (`primeIdealOf_ne_bot_of_isClosed`, with `finitePoints_eq_closedPoints`), so
  `PointCompletionChoice.exists_conj` (in
  [`CompletionChoiceConjugation`](CompletionChoiceConjugation.md)) gives `τ` with
  `c.datum.sepValuation (τ⁻¹ x) ≤ 1 ↔ c'.datum.sepValuation x ≤ 1` for all `x`. Then
  `placeDecompositionField_iff_of_valuation` and `integral_of_valuation_le_one_iff` give the
  hypotheses of `PlaceCompletionDatum.transport`, and `D = c.datum.transport τ _ _` works by the
  previous statement.
