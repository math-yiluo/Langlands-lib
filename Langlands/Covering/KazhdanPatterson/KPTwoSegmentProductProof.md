# Products of two segment representations

`kpTwoSegmentProduct` proves `KPTwoSegmentProductStatement`, the two-segment
formulas of Kaplan, Lapid and Zou, Proposition 7.4. The proof uses
`kpTwoSegmentSocleProductFormulas` for products of segment socles and
`kpTwoSegmentHeadProductFormulasFor` for products of segment cosocles.
The latter uses `kpHeadSingletonBase` for commutation of a length-two
segment with either endpoint singleton and of a length-three segment
with its middle singleton.

The fixed-family formulas apply to any realization of an ordered pair
product. Each inducing tensor in the statement supplies such a
realization by `IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct`.
This specialization gives the length-two and irreducibility conclusions
for the supplied normalized induction.

In the overlapping case, the pair-product formula supplies the degree
identity for the intersection and union. The proof uses that identity
for the ordered Levi shape and applies the same specialization to the
second inducing tensor. In the disjoint case it applies the union formula
with the degree identity that transports the central character and the
union representation to the required ranks. Both parts use the central
character of the original product.

Source. [Kaplan, Lapid and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over
a non-archimedean local field*, Proposition 7.4, p. 1083](https://doi.org/10.1090/ert/659).
