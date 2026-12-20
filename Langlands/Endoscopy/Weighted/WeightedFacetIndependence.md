# A single weighted Lie integral at the hyperspecial facet

`WeightedFacetIndependenceStatement` specializes the comparison in
Waldspurger, *Changement de caractéristique et intégrales orbitales
pondérées*, §7.3, p. 1812, to the neutral unramified form and the constant
facet function of §8.5, p. 1815. It formulates that specialization in the
coordinates of [OrdinaryChart](OrdinaryChart.md). The module states the
comparison and proves positivity of the point count.

The two local fields have residue fields identified with the same finite
field \(k\) of order \(q\). Their tame frames give a common finite unramified
quotient action. The based datum, Levi roots, and Euclidean frame for the
volume of the projected height polytope are fixed. The rank of the character
lattice is at most \(N\) and the residue characteristic satisfies
`WaldspurgerGood N`. Both local families have integral pinnings with unit
scalings and use the standard compact measures.

The parameters are integral and ambient regular. Each chart identifies a
toral lift of its parameter with the base point over the separable closure.
The two lifts give the same graded label in those coordinates. The ordinary
classes to compare admit a common integral sum of Levi coroots whose images
in the two centralizer coinvariant groups are their cup-normalized indices.
This uses the coroot image description of the neutral fibre in §7.1,
p. 1811. The statement quantifies over such lifts directly.

For each model separately, `specialCount` is the number \(n\) of rational
points of the reductive special fibre and `specialDim` is its Lie dimension
\(d\). Affineness and smoothness imply finiteness of the group of points by
`finite_rationalPoints`, and the identity gives `specialCount_pos`. With
\(a=n q^{-d/2}\) and \(h\) the mass of the centralizer's maximal compact
under the reduction measure, `facetTerm` scales the quotient measure by
\(a/h\) and uses \(a^{-1}\) times the Lie lattice indicator. It includes
the square root of the normalized absolute discriminant in the ambient Lie
algebra as in §5.2, p. 1785. See [FacetComparison](FacetComparison.md)
and [OrdinaryMatching](OrdinaryMatching.md) for the measure changes.
The conclusion equates the two resulting individual integrals. It assumes
neither an identification of the valuation rings nor equality of the two
special fibre point counts.
