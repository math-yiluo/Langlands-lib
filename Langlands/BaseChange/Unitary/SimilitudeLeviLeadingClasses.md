# The leading conjugacy classes of a similitude Levi

Fix a field chart for the base coefficients. The map on linear blocks
induced by coefficient extension is ordinary general linear base change in
this chart (`baseChange_linearBlockBaseEquiv`). Consequently the leading
norm equation up to conjugacy amounts to `IsNormAssociated` for the cyclic
coefficient algebra. This uses `cyclicNorm_eq_orderedNorm` and moving the
conjugating matrix to the opposite side of the equation.

`leadingNormFibre` imposes these norm equations on all leading blocks.
`leadingNormFibre_nonempty_iff` expresses existence of a tuple as existence
of norms for all the field blocks. `leadingNormFibre_single` applies the
injectivity on twisted classes in `cyclicNormLemma` to each pair of blocks,
using the composite of the two norm conjugators. The resulting conjugators
form one element of the product. Ordinary conjugacy in each block similarly
gives ordinary conjugacy in the product.

`ordinaryMiddleFibre` and `ordinaryMultiplierFibre` use these ordinary
classes and the two stable-fibre criteria from `SimilitudeLeviProductFibres`
to give `OrbitalProductFibre` structures. When the leading norm fibre is
nonempty, `twistedMiddleFibre` and `twistedMultiplierFibre` do the same for
twisted classes, using the product formulas for the action and the norm.
Thus the projection of representatives applies also when the last norm
fibre is empty.
