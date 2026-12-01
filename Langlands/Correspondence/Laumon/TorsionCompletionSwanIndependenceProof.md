# Independence of the torsion Swan conductor from the completion choice

This module proves `TorsionCompletionSwanIndependenceStatement`, stated in
[`TorsionEulerPoincareInputs`](TorsionEulerPoincareInputs.md):

- `torsionCompletionSwanIndependence : TorsionCompletionSwanIndependenceStatement.{u}`.

Let `k` be a finite field and `X` a curve over `k` (smooth of relative dimension one, locally of
finite type, separated and quasi-compact, with `X.left` integral). For every closed point `z` of
`X` there is a completion choice at `z` (`PointCompletionChoice X.left z`), and for every
nonempty open `U ⊆ X`, every field `Λ`, every étale sheaf `F` of `Λ`-modules on `U` and every two
completion choices `c`, `c'` at `z`,
`torsionCompletionSwan Λ F c.datum = torsionCompletionSwan Λ F c'.datum`.

This is clause 3 of `TorsionEulerPoincareStatement` in [`EulerPoincare`](EulerPoincare.md), in
the generality of a smooth (not necessarily proper) curve and an arbitrary coefficient field.
Mathematically: the places of `K(X)^sep` above `z` are permuted transitively by
`Gal(K(X)^sep / K(X))`, and conjugating a completion datum by a Galois element does not change
the Swan conductor.

## Proof

`torsionCompletionSwanIndependenceStatement_of_existence_of_transport` (in
[`TorsionCompletionSwanTransport`](TorsionCompletionSwanTransport.md)) derives the statement from
two inputs, both proved in the Library:

- `PointCompletionChoiceExistenceStatement`, proved as `pointCompletionChoiceExistence` in
  [`PointCompletionChoiceExistence`](PointCompletionChoiceExistence.md): completion choices exist
  at every closed point of such a curve;
- `TorsionCompletionSwanTransportStatement`, proved as `torsionCompletionSwanTransport` in
  [`TorsionCompletionSwanTransportProof`](TorsionCompletionSwanTransportProof.md): for two
  completion choices `c`, `c'` at `z`, some completion datum at the place of `c'` has the torsion
  Swan conductor of `c.datum`.

The theorem applies the reduction to these two proofs.
