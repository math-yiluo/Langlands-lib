# Positive depth on split tori and their Weil restrictions

`minimalCongruentPoints_eq_geometric_of_split` identifies the positive
minimal congruent subgroup of a split torus over the maximal unramified
extension of a local field with its geometric character congruence
subgroup. `minimalCongruentPoints_eq_geometric_of_weil_split` gives the
same identification for a torus $U$ over $K=F^{\mathrm{nr}}$ equipped
with an isomorphism to $\operatorname{Res}_{L/K}T$, where $L/K$ is
finite Galois and $T$ is split over $L$.

Both results follow from the induced case of the torus filtration
comparison. `GeneralLinearParahoric.isInducedTorus_of_isSplitTorus`
uses the trivial splitting extension to show that the split torus is
induced. For the second assertion,
`AffineWeil.isInducedTorus_commGroupScheme` preserves inducedness under
finite separable Weil restriction. `IsInducedTorus.of_iso` transports
this property to $U$, so $U$ need not be split over $K$.

In each case `minimalCongruentPoints_eq_localTorusFiltration_of_induced`
identifies the minimal congruent filtration with the standard one.
At positive depth `localTorusFiltration_eq_geometric_of_induced` then
removes the Iwahori condition. The two lemmas apply separately in each
field's own normalization. In particular, applying them at $r$ and $er$
for $r,e>0$ leaves the comparison of the two geometric character tests
to a separate valuation and character calculation.
