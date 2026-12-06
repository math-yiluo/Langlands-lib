# Unitary-pair comparison for Harris summand cohomology

The matrix chart identifies the archimedean pair of the Harris similitude
group with its matrix model. The map `harrisPacketUnitaryPairInclusion`
transports the inclusion of the unitary stabilizer pair back through this
chart. The compact Lie algebra condition follows from the chart's description
of the centralizer of the Shimura complex structure.

Let \(S\) be a compact- and Lie-stable subspace of the finite vectors of a
Harris representation \(P\), and let \(\xi\) be an algebraic coefficient
representation. Suppose \(P\) and \(\xi\) have inverse central characters and
\(P\) has the infinitesimal character of \(\xi^\vee\). Then
`harrisPacketSummandUnitaryCohomologyEquiv` identifies the relative cohomology
with coefficients in \(S\otimes_{\mathbb C}\xi_{\mathbb C}\) with the relative
cohomology of the restricted actions on the unitary pair, in every degree.

The compact group projection removes a positive real scalar. The character
values of this scalar on the two tensor factors are inverse, so it acts as
the identity on the tensor product. The Lie projection removes a multiple of
the split central generator \(Z\), whose matrix component is the identity
and whose multiplier component is \(2\). Its image in the enveloping algebra
is central because \(Z\) commutes with the Lie generators. Evaluating the
infinitesimal character there gives a scalar on \(S\) and the opposite scalar
on \(\xi_{\mathbb C}\), using the negative transpose for the action on the
dual. Thus \(Z\) acts by zero on the tensor product. The projection and
inclusion give inverse maps on relative cohomology by
`cohomologyEquivOfSplitProjection`, since the removed Lie direction belongs
to the compact Lie subalgebra and relative cochains vanish on it.

This comparison is derived from the split scalar formulas for the Harris
matrix pair and from the functoriality of relative Lie algebra cohomology.
It formalizes the removal of the real split central direction in the setting
of Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties* (1992), p. 659, and the relative cohomology complex of
Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations
of reductive groups*, 2nd ed. (2000), I.1–2.
