# Lowest K-type of a discrete series

`Langlands.RealReductive.DiscreteSeriesLowestKTypeStatement` concerns an
inner-type linear real reductive group with connected `⁰G`. The statement uses
`R.zeroReductive` on `⁰G` and takes a compact Cartan subalgebra `𝔱` and a discrete
series of regular Harish-Chandra parameter `λ`. The positive system `Δ` consists
of the roots positive on `λ`, and `Δₖ` consists of the members of `Δ` whose root
spaces lie in the complexified Lie algebra of the maximal compact subgroup.
Write `ρ` and `ρₖ` for their half sums.

The multiplicity is expressed on the smooth `K`-finite space for every pair
of actions satisfying `IsHarishChandraModuleOf`. At weight `ν`, the intersection of kernels
in `compactHighestWeightSpace` gives the vectors on which `1 ⊗ X` acts by
`ν(X)` for all `X ∈ 𝔱` and which every positive compact root space annihilates.
These vectors give one highest-weight line per copy of the `K`-type of that
weight. The requirement that this space have dimension one at
`λ + ρ − 2ρₖ` gives multiplicity one. At any weight where the space is
nonzero, the weight is `λ + ρ − 2ρₖ` plus the sum of a list of roots in `Δ`.
The list allows repetitions and the empty sum.

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1–5.2,
printed p. 40, give the normalization of the parameter and both multiplicity
assertions. Their proof of II.5.4, printed p. 41, uses the central torus and
semisimple decomposition for connected groups with compact centre. In the
finite-dimensional infinitesimal-character setting of II.5.3 (b),
printed p. 41, the highest weight is `ν = λ − ρ`. The lowest weight above
then reads `ν + 2ρₙ`, with `ρₙ = ρ − ρₖ`.

Wallach, *On the Enright–Varadarajan Modules: A Construction of the Discrete
Series* (1976), equations (2)–(3), printed p. 81, states the lowest-weight
formula and multiplicity bound. Theorem 1.1, printed p. 82, gives the
multiplicity-one construction. Theorems 4.1 and 4.5, printed pp. 98 and 100,
give the square integrability and the identification with the discrete
series. These results explain the use of the formula on the original group
via a finite central cover of the semisimple factor and its compact central
torus.
