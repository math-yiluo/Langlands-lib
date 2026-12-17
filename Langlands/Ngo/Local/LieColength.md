# Lie colength for the normalized cameral comparison

This specializes the invariant tensor calculation to the morphism used
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.8,
printed pp. 48–49. Write \(R=K[[t]]\), \(B\) for the finite cameral
algebra of the arc, and \(\widetilde B\) for its normalization in
the generic fibre. Suppose the affine group \(G\) has a comparison
with the fixed Weil functor for \(B\) satisfying
`FixedWeil.TangentComparison`. Suppose the affine group \(H\)
represents the fixed Weil functor for \(\widetilde B\).

The morphism \(G\to H\) is reconstructed from `normalizedComparison`.
`normalization_points` verifies that its effect on characters is induced
by \(B\to\widetilde B\), by cancelling the point isomorphism of \(H\)
with its inverse. For finite free character lattice and finite Weyl group
of order invertible in \(K\), `lieNormalizationEquiv` then identifies the
cokernel of the differential over \(R\) with
\[
  \big((\widetilde B/\operatorname{im}B)\otimes_K\mathfrak t\big)^W.
\]
Indeed `lieTensorCokernel` first gives the cokernel on invariant tensors,
and `lieDefectEquiv` passes to the invariants of the tensor quotient.

If this invariant space is finite dimensional over \(K\), `lieColength_eq`
computes the colength as its dimension, viewed in \(\mathbb N_\infty\).
The proof transports length across the equivalence, uses
`powerSeries_length_eq` to restrict scalars to the coefficient field,
and applies the formula for length over a field.
