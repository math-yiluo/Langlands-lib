# The finite-level equivariant section system of the Betti lattice

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, consider the inverse system of the finite coefficient
sheaves with values in `Λ / m^j Λ`, built on the Shimura variety from its
Galois étale tower. The limit of this system is integral, and Harris–Taylor
obtain their field-valued sheaf by extending scalars from it. This module
assembles the topological finite sections of
`Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeDescent`, defined on complex
points, into the corresponding inverse system of `R`-modules on each open `O`
of the complex points at the level `U`. No extension of scalars occurs here.
Throughout `m ≠ 0`; `Sec(O, j)` denotes
`cmHarrisBettiCoefficientSections D C ρ p U m hm O j`, the equivariant
locally constant functions on the preimage of `O` at the fine coefficient
level `V(j)`.

## Transitions

`cmHarrisBettiCoefficientProjection_equivariant` states that if `y` is
obtained from `x` by a rational similitude `γ` on both coordinates and a
right element `unop a`, then the deck action of `a` sends the fine image of
`x` to the fine image of `y`. Only the right transporter changes the fine
point.

For an arrow `f : i ⟶ j` of `ℕᵒᵖ`, `cmHarrisBettiCoefficientReduce D C ρ p U
m hm O f` is the `R`-linear map `Sec(O, i) → Sec(O, j)`. On the image of a
point `x` it reduces the value at the fine image of `x` at level `i`
(`cmHarrisBettiCoefficientReduce_apply`). It is defined by descent through
the quotient map to level `j`. Two points with the same image at level `j`
differ by `γ` and a right element of the ordinary subgroup of `V(j)`. Write
that element as `unop a` with `a` in `V(j)`. The deck action of `a` at level
`i` relates the two fine images, and equivariance applies the coefficient
action of `a` at level `i`. The coefficient reductions intertwine the actions
of the same coarse element, and the class of `a` is trivial in `U / V(j)`.
Hence the reduced values agree. The same computation gives equivariance of
the descended function.

`cmHarrisBettiCoefficientSectionSystem D C ρ p U m hm O : ℕᵒᵖ ⥤ ModuleCat R`
is the resulting inverse system. Identities and composites are checked on the
image of the coarse preimage with `cmHarrisBettiCoefficientSections_ext`.

## Restriction and reduction

For `O' ≤ O`, `cmHarrisBettiCoefficientSectionsRestrict` restricts a section
along the inclusion of fine preimages, and
`cmHarrisBettiCoefficientSectionSystemRestrict` is the corresponding natural
transformation of inverse systems. It commutes with the transitions because
both are computed at the fine images of a point of the coarse preimage.

`cmHarrisBettiLatticeReduce_restrict` states that the reduction
`cmHarrisBettiLatticeReduce` of an integral Betti-frame section commutes with
restriction of opens.
`cmHarrisBettiCoefficientReduce_latticeReduce` states that applying the
transition `f : i ⟶ j` to the `i`-th reduction of an integral section gives
its `j`-th reduction, because the coefficient transitions are induced by the
identity of the lattice (`cmHarrisCoefficientDiagram_transition_mk`).
`cmHarrisBettiLatticeReduceDiagram D C ρ p U m hm O` packages the reductions
of `cmHarrisIntegralBettiLocalSections D C ρ p U O` as a cone over the
inverse system.
