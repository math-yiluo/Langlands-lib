# Endoscopic restriction on the regular locus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 1.9.2 on p. 19
and the proof of Proposition 2.5.1 on pp. 37–38, compares the two cameral
tori over the inverse image of the ambient regular open. This is the split
affine functor formulation of that comparison for arbitrary root subdata.

`CameralTransferRegularStatement` takes finite reduced root data $G,H$ on
the same pair of finite free lattices, with $H$ a root subdatum of $G$ and
the field of good characteristic for both choices of base. An affine test
for $H$ is `AmbientRegular` if the image of the discriminant for $G$ under
the composite structure homomorphism is a unit. The statement requires
that the discriminant for $H$ is then a unit too and that `transferPoints`
and `transferRootPoints` are bijective on every such test. This includes
algebras with nilpotents. The statement makes no identification with the
Kostant centralizers and does not address outer forms.

The module proves two reductions. First, `transferRootPoints_bijective`
uses `mem_rootPoints_of_unit` for the ambient group. The unique preimage of
an element of the target root subgroup under a bijection of fixed points
automatically lies in the source root subgroup. Second, units stay units
after extension of the test algebra. Thus `transfer_isIso_of_bijective`
turns the two pointwise bijectivity assertions into isomorphisms of group
functors after restriction to any affine base over this open. The module
states the universal bijectivity assertion without proving it.
