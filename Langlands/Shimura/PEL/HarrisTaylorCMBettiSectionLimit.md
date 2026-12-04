# Compatible finite sections and integral Betti sections

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, attach to a lattice an inverse system of finite
coefficient sheaves, with values in the reductions of the lattice. The inverse
limit of this system is an integral sheaf, and Harris–Taylor obtain their
field-valued sheaf by extending scalars from that limit to an algebraic
closure of `ℚ_ℓ`. Kottwitz, *On the λ-adic Representations Associated to Some
Simple Shimura Varieties*, Invent. Math. 108 (1992), p. 655, attaches an
`L`-local system to a representation irreducible over an algebraic closure of
`L`, and states that this local system, extended to `L_λ`, comes from a smooth
`L_λ`-sheaf over the reflex field.

This module proves an integral statement on the complex points, derived from
these constructions; no extension of scalars occurs in it. The finite
constituents are modelled topologically by the equivariant locally constant
functions of `Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeDescent`. The
integral Betti sections are those of
`Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice`, defined by the lattice
transported by the Betti frame; Kottwitz does not use this transported
lattice. On each open `O` of the complex points at the level `U`, the module
gives an `R`-linear equivalence between the integral Betti-frame sections and
the compatible families of finite-level topological sections. Here the modulus
is the coefficient prime `ℓ = harrisCoefficientPrime p`, which is nonzero, and
`L(O)` denotes the module of compatible families
`ModuleCat.sectionsSubmodule (cmHarrisBettiCoefficientSectionSystem D C ρ p U ℓ hℓ O)`.

## Reductions of integral sections

`cmHarrisBettiSectionToLimit D C ρ p U O` sends an integral Betti-frame
section in `cmHarrisIntegralBettiLocalSections D C ρ p U O` to the family of
its reductions `cmHarrisBettiLatticeReduce`. Compatibility is
`cmHarrisBettiCoefficientReduce_latticeReduce`.

## The inverse construction

Let `t` be a compatible family and `x` a point of the preimage of `O` in
`C.Domain × Gf`. The values of the components of `t` at the fine images of
`x` form a compatible family in the reductions of the lattice
`Λ = harrisLattice ρ p Kf`. Since `Λ` is `ℓ`-adically complete
(`isAdicComplete_harrisLattice`), they come from a unique relative value in
`Λ`. Its image under the transported frame `cmHarrisBettiLatticeFrame` is a
value in the Betti frame at `x`.

If `y` is obtained from `x` by a rational similitude `γ` on both coordinates
and a right level element `k`, the relative value at `y` is the transporter
of `k⁻¹` applied to the relative value at `x`. This follows from the deck
equivariance at each finite stage, because the reductions separate the
points of `Λ`. In the Betti frame this becomes the equivariance required of
integral sections.

Local constancy in the Betti frame needs `[LocallyConnectedSpace C.Domain]`
and is proved by `Langlands.Topology.isLocallyConstant_of_separatingReductions`
(module `Langlands.Topology.LocallyConstantAdelicSections`), applied to the
open subgroup `Kf`. Each finite reduction is locally constant on the coarse
preimage, and the reductions separate the relative values at points with
the same finite-adelic coordinate. On a connected slice with fixed
finite-adelic coordinate all reductions are therefore constant, so the value
is constant there. Right-level invariance extends it to the corresponding
open coset.

## The comparison

`cmHarrisBettiSectionLimitEquiv D C ρ p U O` is the `R`-linear equivalence
from the integral Betti sections to `L(O)` given by
`cmHarrisBettiSectionToLimit`. Injectivity compares all reductions of the
relative values at each point. Surjectivity uses the inverse construction,
whose reductions are the given components.

`cmHarrisIntegralBettiEvaluation D C ρ p U O x` evaluates an integral section
at `x`, with values in `cmHarrisBettiLattice D ρ p U x.val.2`, the lattice at
the finite-adelic coordinate of the point underlying `x`.
`cmHarrisIntegralBettiEvaluation_bijective_of_finite` states that if, at
every finite stage, evaluation at the fine image of `x` is bijective on the
finite sections, then integral evaluation at `x` is bijective. Injectivity
follows from the equivalence and the finite injectivity. For surjectivity,
lift the reductions of the prescribed relative value by the finite inverses.
The lifts are compatible because the transitions reduce the value at the
same point. The section assembled from this family takes the prescribed
value.
