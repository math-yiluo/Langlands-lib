# Descent of reduced Harris Betti lattice sections through the actual coefficient levels

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, define the finite-level coefficient sheaf attached to a
lattice `Λ` and an integer `j` on the Shimura variety of a level `U`, which
is a scheme. They use the Galois étale tower of the variety and a smaller
level `V(j)` such that the action of `U` on `Λ / m^j Λ` factors through the
finite quotient `U / V(j)`. Sections over an étale test object are functions
on the connected components of the pulled-back cover of level `V(j)`, with
values in `Λ / m^j Λ` and equivariant for that quotient.

This module works with a topological model of this construction on complex
points. Its finite sections are the equivariant locally constant functions on
the preimage of an open in the complex points at the level `V(j)`, with values
in `Λ / m^j Λ`. The fine subgroup is the kernel of the action on the lattice
reduction: its ordinary part is the congruence kernel. The residual group
`U / V(j)` acts on the fine preimage, and the finite sections are equivariant
for it. The module maps the integral Betti-frame sections of
`Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice` to these finite sections.
Throughout, `m ≠ 0`,
`V(j) = cmHarrisCoefficientLevel D ρ p U m hm j` is the actual fine
coefficient level, and `Λ = harrisLattice ρ p Kf` for the ordinary compact
level `Kf = CompactOpenLevel.inverseOpposite U.obj`.

## The tower of complex points

The complex points at a level are a double quotient of
`C.Domain × Gf`. `cmHarrisComplexPointTower_inclusion_projection` states that
the map of the tower at an inclusion arrow is induced by the identity of
`C.Domain × Gf`. `cmHarrisComplexPointTower_inverseArrow_projection` states
that at the inverse normal arrow of `a` it is right multiplication of the
finite-adelic coordinate by `MulOpposite.unop a`.
`isQuotientMap_cmHarrisComplexProjection` records that the projections are
quotient maps. `mem_cmHarrisBettiCoefficientLevel_iff` identifies the
ordinary subgroup of `V(j)` inside `Kf` with the congruence kernel
`harrisCongruenceKernel ρ p Kf m j`.

`cmHarrisBettiFineToCoarse D C ρ p U m hm j` is the continuous map from the
complex points at `V(j)` to those at `U`;
`cmHarrisBettiFineToCoarse_projection` computes it on representatives.

## Fine preimages of an open

Fix an open `O` of the complex points at `U`.
`cmHarrisBettiCoefficientProjection D C ρ p U m hm O j` maps the preimage of
`O` in `C.Domain × Gf` to the preimage of `O` at the level `V(j)`, and
`isQuotientMap_cmHarrisBettiCoefficientProjection` proves that it is a
quotient map (the restriction of a quotient map to the preimage of an open
set). `cmHarrisBettiCoefficientDeck` is the action of an element of `U` on
the fine preimage, given by the inverse normal arrow of the tower.

`cmHarrisBettiCoefficientSections D C ρ p U m hm O j` is the submodule of
functions from the fine preimage to the coefficient module
`Λ / m^j Λ` (the object of `cmHarrisCoefficientDiagram D ρ p U m hm` at `j`)
that are locally constant and satisfy
`t (deck a y) = a • t y` for the coefficient action of the class of `a` in
`U / V(j)`. Two such sections agree if they agree on the image of the coarse
preimage (`cmHarrisBettiCoefficientSections_ext`).

## Descent of reductions

`cmHarrisBettiLatticeReduce D C ρ p U m hm O j` is the `R`-linear map from
`cmHarrisIntegralBettiLocalSections D C ρ p U O` to these sections, where `R`
is `HarrisCoefficientIntegers K p`. On the image of a point `x` it is the
relative reduction `cmHarrisIntegralBettiRelativeReduction` at `x`
(`cmHarrisBettiLatticeReduce_apply`).

The proof descends the locally constant relative reduction through the
quotient map. Two points with the same image at `V(j)` differ by a rational
similitude `γ` acting on both coordinates and a right element `k` of the
ordinary subgroup of `V(j)`. In the relative coordinate the rational action
cancels and `k` acts by `k⁻¹`
(`cmHarrisIntegralBettiRelativeValue_equivariant`). Since `k` lies in the
congruence kernel, so does `k⁻¹`, and it acts trivially on `Λ / m^j Λ`.
The relative reduction is therefore constant on fibres, and
`LocallyConstantQuotient.descend` gives the descended function. For the
equivariance, the deck action of `a` moves a representative `(x, g)` to
`(x, g k)` with `k = unop a`. The relative coordinate is changed by the
transporter of `k⁻¹`, which is the image of `a` under
`CompactOpenLevel.inverseOppositeEquiv U.obj`. By
`cmHarrisCoefficientDiagram_action_mk` this is the coefficient action of the
class of `a`. Additivity and compatibility with
scalars hold pointwise on the image of the coarse preimage.
