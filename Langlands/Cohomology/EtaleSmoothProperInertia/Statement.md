# Inertia acts trivially on the cohomology of a variety with a smooth proper model

The module `Langlands.Cohomology.EtaleSmoothProperInertia.Statement` states one
proposition, `SmoothProperModelInertiaStatement`, with universe parameters `wS`
and `wR`. It proves nothing.

## The statement

Let `F` be a number field, `v : Global.FinitePlace F` a finite place and
`O_(v) = v.valuationSubringAtPrime F` the valuation ring of `v` inside `F` (the
localization of the integers of `F` at `v`). The proposition quantifies over:

- schemes `X`, `𝒳`, `X̄` in `Scheme.{0}`, a morphism `s : X ⟶ Spec F`, a smooth
  proper morphism `f : 𝒳 ⟶ Spec O_(v)` and `j : X ⟶ 𝒳` such that the square
  `j, s, f, Spec F ⟶ Spec O_(v)` (the spectrum of the inclusion
  `algebraMap O_(v) F`) is a pullback: `X` is the generic fibre of `𝒳`;
- `π : X̄ ⟶ X` and `s̄ : X̄ ⟶ Spec F̄`, with `F̄ = AlgebraicClosure F`, such that
  `π, s̄, s, Spec F̄ ⟶ Spec F` is a pullback: `X̄ = X ×_F F̄`;
- a family `g : Gal(F̄/F) → (X̄ ⟶ X̄)` with `g σ ≫ π = π` and
  `g σ ≫ s̄ = s̄ ≫ Spec σ`. By the pullback property these conditions determine
  `g σ`: it is `1 × Spec σ`;
- a commutative ring `R` in `Type`, an étale sheaf `𝓜` of `R`-modules on `𝒳` with
  `IsFiniteLocallyConstantEtaleSheaf 𝓜` (étale locally constant with finite
  value, the predicate of `Langlands.Cohomology.EtaleFiniteness.ProperStatement`),
  and a natural number `N` with `N • 𝟙 𝓜 = 0` and `(N : 𝓞 F) ∉ v.asIdeal`;
- an étale sheaf `M` of `R`-modules on `X` with an isomorphism `j⁻¹ 𝓜 ≅ M`;
- instances `HasDerivedCategory.{wS}` for étale sheaves of `R`-modules on `X̄`
  and `HasDerivedCategory.{wR}` for `R`-modules, a degree `q` and an element `i`
  of `localInertia v`, the inertia subgroup of the absolute Galois group of the
  completion `F_v`.

Write `σ_i ∈ Gal(F̄/F)` for the image of `i` under `localRestriction v ι`, with
`ι = chosenClosureEmbedding (NumberField.FinitePlace.embedding v)` Mathlib's
chosen embedding of algebraic closures (module
`Langlands.Shimura.DecompositionGroupAction`). The conclusion is that the
endomorphism

`cohomologyPullbackWithCoefficients (g σ_i) R q α`

of `H^q(X̄, π⁻¹ M)` is the identity, where `α : (g σ_i)⁻¹ π⁻¹ M ⟶ π⁻¹ M` is the
composite of `inverseImageComp R π (g σ_i)` (the identification
`(g σ_i)⁻¹ π⁻¹ = (g σ_i ≫ π)⁻¹`) and `inverseImageCongr R` of the equality
`g σ_i ≫ π = π`. The operator `cohomologyPullbackWithCoefficients` (module
`Langlands.Geometry.EtaleGeometricCoefficientPullback`) is pullback in étale
cohomology along `g σ_i` followed by the cohomology of `α`. This is the
operator by which the Library lets `σ_i` act on the cohomology of the geometric
CM levels (`cmHarrisGeometricGaloisCohomologyAction_obj_ρ` in
`Langlands.Shimura.PEL.HarrisTaylorCMGeometricGaloisCohomology`). Since the
inertia elements form a subgroup, the conclusion does not depend on whether one
lets `σ` act through `g σ` or `g σ⁻¹`.

In words: if `X` has a smooth proper model over `O_(v)` to which the
coefficients extend as a finite locally constant sheaf with torsion prime to
`v`, then `H^q(X ×_F F̄, M)` is unramified at `v`.

## Source

Milne, *Étale cohomology* (1980), VI, Corollary 4.2 (smooth specialization of
cohomology groups), printed p. 230, source `milne-1980-etale-cohomology`: for
`π : Y ⟶ X` proper and smooth and `F` a constructible locally constant sheaf on
`Y` whose torsion is prime to `char(X)`, every `R^i π_* F` is constructible and
locally constant, with stalk `H^i(Y_x̄, F|Y_x̄)` at a geometric point `x̄`. With
`π = f`, `Y = 𝒳` and base `Spec O_(v)`, whose residue characteristics are `0`
and the residue characteristic of `v` (so `N ∉ v` makes the torsion of `𝓜` prime
to `char(Spec O_(v))`), the sheaf `R^q f_* 𝓜` is locally constant on the trait
`Spec O_(v)`. Its stalk at the geometric generic point is `H^q(X̄, π⁻¹ M)` with
its Galois action, which therefore factors through the étale fundamental group
of `Spec O_(v)`; the inertia group at `v` lies in the kernel of
`Gal(F̄/F) ⟶ π₁(Spec O_(v))`. The proposition is this consequence, written with
the Library's étale cohomology, inverse image and Galois operators.

The predicate `IsFiniteLocallyConstantEtaleSheaf` is the Library's form of
"constructible and locally constant" for sheaves of modules: an étale cover on
which the sheaf is constant with a finite value.

## Use

`Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedReduction` applies
this proposition to the geometric CM levels, with the models and coefficient
extensions of `CMHarrisGoodReductionModelsStatement`.
