# Geometric CM torsion coefficients are finite locally constant

This module reduces `HarrisCMCohomologyFiniteStatement` (module
`Langlands.Cohomology.HarrisCMCohomology.Statement`) to the finiteness theorem
for proper schemes, `ProperEtaleFinitenessStatement` (module
`Langlands.Cohomology.EtaleFiniteness.ProperStatement`, SGA 4 XIV,
Corollaire 1.2, for finite locally constant coefficients). It proves that
every coefficient stage involved is finite locally constant, and that the
proper-scheme finiteness statement for the geometric level `X̄_U` implies the
target statement.

## Setting

The binders are those of `Langlands.Cohomology.HarrisCMCohomology.Statement`,
in the same order and at universe zero: the CM data `D`, `C`, the named
premises from `preservation` to `htor`, the representability premise `q`, a
small level `U : SmallCMLevel D`, the coefficient data `K`, `W`, `ρ`, the
finite place `p`, the modulus `m` with `hm : m ≠ 0`, and `existence`,
`geometry`, `hRigid`. Write `R = HarrisCoefficientIntegers K p`, `X_U` for the
original CM level `(cmSchemeTower … q).obj U`, and
`X̄_U = (cmGeometricSchemeTower … q).obj U` for its base change to
`F̄ = AlgebraicClosure F`, with projection
`(cmGeometricProjection … q).app U : X̄_U ⟶ X_U`. For `k : ℕᵒᵖ`, let `A_k`
be the stage `(cmHarrisCoefficientSystem …).obj k` on `X_U` and `B_k` the
stage `(cmHarrisGeometricCoefficientSystem …).obj k` on `X̄_U`; by definition
`B_k` is the inverse image of `A_k` along the projection.

## Declarations

### `cmHarrisCoefficientSystem_isFiniteLocallyConstant`

For every `k`, `A_k` is finite locally constant
(`IsFiniteLocallyConstantEtaleSheaf`). The Lean proof applies
`isFiniteLocallyConstantEtaleSheaf_of_overPullbackIso` (module
`Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage`) to:

- the covering object `V`, the stage-`k` object of the coefficient cover
  diagram `cmHarrisCoefficientEtaleDiagram`;
- the surjectivity of its structure map, the third component of
  `cmHarrisCoefficientEtaleDiagram_isFiniteGeometricTorsor k`
  (`IsFiniteGeometricTorsor` asserts finiteness of the group, finiteness and
  surjectivity of the cover, and the free transitive action on geometric
  points);
- the finite module `M`, the stage-`k` coefficient module of
  `cmHarrisCoefficientDiagram`, finite by `cmHarrisCoefficientDiagram_finite`;
- the slice isomorphism `cmHarrisCoefficientSystemTrivialization k` between
  the restrictions of `A_k` and of the constant sheaf with value `M` to the
  slice over `V`.

### `cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant`

For every `k`, `B_k` is finite locally constant: it is the inverse image of
`A_k` along the projection `X̄_U ⟶ X_U`, and
`IsFiniteLocallyConstantEtaleSheaf.inverseImage` (same module as above)
says that inverse image preserves finite local constancy.

### `harrisCMCohomologyFinite_of_properEtaleFiniteness`

Assume `ProperEtaleFinitenessStatement` for the structure morphism
`((cmGeometricOverTower … q).obj U).hom : X̄_U ⟶ Spec F̄` and the coefficient
ring `R`. Then `HarrisCMCohomologyFiniteStatement` holds for the same binders.

The hypotheses of `ProperEtaleFinitenessStatement` are met: `F̄` is
separably closed (Mathlib's instance for algebraically closed fields), and the
structure morphism is proper by the instance `cmGeometricOverTower_isProper`
of `Langlands.Shimura.PEL.HarrisTaylorCMGeometricProjective`, which holds for
all binders. The `degree`-th module of `cmHarrisGeometricCoefficientCohomologySystem`
at `r` is by definition `EtaleDerivedSections.cohomology X̄_U R degree`
applied to `B_r`. So the Lean proof applies the assumed statement to `B_r`,
with `cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant r` as its
finite-local-constancy hypothesis, in degree `degree`.

## Provenance

The reduction is derived. It is steps 1, 2 and 4 of the finiteness argument
on the page of `Langlands.Cohomology.HarrisCMCohomology.Statement`, with the
form of SGA 4 XIV 1.2 recorded as `ProperEtaleFinitenessStatement`. That form
takes finite locally constant sheaves of `R`-modules and computes cohomology
with `EtaleDerivedSections.cohomology` directly, so the constructibility and
change-of-coefficients steps of that page are not needed here. Harris uses
the finiteness of these cohomology modules in the proof of Proposition 4.10
of *Galois properties of cohomological automorphic forms on GL(n)* (1999),
printed p. 312.

## Scope

This module does not prove `ProperEtaleFinitenessStatement`.
`harrisCMCohomologyFinite_of_properEtaleFiniteness` takes it as a hypothesis,
for the single morphism `X̄_U ⟶ Spec F̄` and the single ring `R`, both at
universe zero.
