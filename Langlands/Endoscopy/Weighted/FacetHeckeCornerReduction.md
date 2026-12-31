# Realization from the double-coset partition

`Transport.heckeCornerCriterion` proves `Transport.HeckeCornerCriterionStatement`
by applying `Transport.exists_heckeCornerEquiv`, an internal criterion for the
realization in `FacetHeckeRealization`. Fix a compact open subgroup $K$
and a Haar measure on a Hausdorff topological group with its Borel measurable
space. Assume a lifting relation on the common Iwahori–Weyl group that
admits lifts, lifts the identity to the identity, and respects multiplication.
Lifts of each element must give just one double coset, with every double
coset arising from a unique element. Assume also the index formula for
lifts, multiplicativity of the parameters on length-additive pairs, and
spanning by the standard elements. For each simple reflection require its
coset to be distinct from $K$ and to form a subgroup together with $K$.

Choose lifts and apply the two identities of `FacetHeckeConvolution`.
The index formula supplies the coefficients and the multiplicativity of
indices. The presentation in `FacetHeckePresentation` gives the algebra
homomorphism. Evaluation at one lift at a time proves independence of the
images of the standard elements since their supports are pairwise disjoint
and their values there are nonzero. Their span is the whole corner by
`HeckeAlgebra.Corner.span_range_doubleCoset` and the partition hypothesis.
The linear map is therefore bijective, giving the asserted equivalence
with the prescribed values on every lift.
