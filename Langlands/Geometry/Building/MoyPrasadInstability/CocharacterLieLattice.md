# Cocharacter tangents in the depth-zero Lie lattice

`Lie.gmUnitTangent R A` is the tangent of the multiplicative group over a
commutative ring $R$ with value $1+\varepsilon$ in the dual numbers of the
commutative $R$-algebra $A$. This extends the field construction
`Lie.gmInfinitesimal 1` to the coefficient rings needed for integral models.
Reduction gives the identity, and changing coefficients preserves this point
by naturality of the units description of the multiplicative group.

For a cocharacter $\chi$ over $R$ and a field $K$ over $R$,
`Lie.cocharacterLieVector_baseChange` identifies the tangent of the
base-changed cocharacter, under the pullback comparison, with the value of
$\chi$ on `gmUnitTangent R K`. The proof applies the pointwise comparison for
base change of a cocharacter and uses the first power character to identify
the two multiplicative tangent points.

For an integral model over a domain with fraction field $K$,
`IntegralModel.lieMap_cocharacter` then computes the generic Lie vector of an
integral cocharacter tangent. Change of coefficients commutes with applying
the cocharacter. The preceding comparison identifies the result on the
generic fibre, where postcomposition by the generic isomorphism gives the
claimed cocharacter of the ambient group.

`ParahoricBuildingData.cocharacterLieVector_mem_zero` applies this calculation
over the ring of integers of a nonarchimedean local field. It assumes the
apartment axioms, the model and order statements used by the Lie filtration
and the minimal congruent centralizer order for the given datum. At an
arbitrary apartment point, `exists_moyPrasadModelCocharacter` lifts any
cocharacter of the apartment torus to the depth-zero model. The calculation
identifies its tangent image with the given cocharacter Lie vector, and
`moyPrasadLieFiltrationEquiv` places that image in the real-indexed
Moy–Prasad Lie filtration at depth zero.
