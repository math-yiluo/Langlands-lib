# Scalar lifts and determinant powers in a covered block

`blockScalarPreimage p` is the full inverse image of the adelic scalars
under a projection $p$ to the adelic linear group. `blockRationalScalars σ`
is the image of the scalar matrices over the number field under a rational
splitting. The latter subgroup lies in the former when the composite
projection is the diagonal embedding, by compatibility of scalar matrices
with change of rings.

The commutation results are internal applications of the local theorem
`centerPreimage_le_centralizer` from `DeterminantPowerSpecialPair`. The
construction parallels the passage from local to global centrality in
`KPTraceAdelicCentralScalars`. Here a scalar lift is arbitrary and the
second element has determinant an $n$th power.

* `KPTraceCoverData.local_scalar_commute` transfers the two elements to
  Bruhat coordinates. The diagonal cocycle identity and skew symmetry of
  the Weil Hilbert pairing allow the local centralizer theorem to apply.
  Injectivity transports the commutation back.
* `scalar_commute_idelePower` lifts both adelic elements to the restricted
  product. Each coordinate has the required scalar or determinant-power
  property. The coordinate commutations give equality of the two products
  before and hence after passage through the covering map.
* `blockScalar_commute_power` uses `fullBlockEquiv` with the cover in the
  block rank. Compatibility with the block projection identifies both
  subgroup conditions, so the adelic commutation passes to the block.
