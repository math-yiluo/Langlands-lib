# The range of degrees of the Harris CM cohomology from two geometric inputs

This file proves `CMHarrisKottwitzCohomologyDegreeBoundStatement`
(`HarrisTaylorCMKottwitzTraceIdentityInputs.lean`) from two statements:

- `Langlands.Geometry.EtaleDerivedSections.TorsionCohomologicalDimensionStatement`
  (`Langlands/Geometry/EtaleCohomologicalDimensionStatement.lean`), the bound
  `cd(X) ≤ 2 dim X` for a scheme of finite type over a separably closed field (SGA 4, Exp. X,
  Cor. 4.3; Milne, *Étale cohomology*, VI, Thm. 1.1);
- `CMLevelRelativeDimensionStatement`
  (`HarrisTaylorCMLevelDimensionStatement.lean`), the relative dimension `n - 1` of the
  schemes representing the Harris CM moduli problem (Harris–Taylor 2001, §III.1).

Neither statement is proved in these files. The mathematics is Kottwitz (1992), which uses
the range `0 ≤ i ≤ 2 dim S_K` of the cohomology in §5 (printed p. 661) and in (6.1) (printed
p. 664); `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.

## Main theorem

`cmHarrisKottwitzCohomologyDegreeBound_of_inputs` takes `hcd :
TorsionCohomologicalDimensionStatement.{0}` and `hdim : CMLevelRelativeDimensionStatement …` and
proves `CMHarrisKottwitzCohomologyDegreeBoundStatement.{wS, wR} … q ρ existence geometry hRigid U`,
with the parameters of that statement and no further hypothesis. After introducing the
division hypothesis `hdiv`, the hypothesis `hn`, the place `ℓ`, the derived-category
instances, the place `λ` and the degree `i > 2(n - 1)`, the proof has three steps.

1. **Dimension of the geometric level.** `topologicalKrullDim_cmGeometricSchemeTower_le` shows
   `topologicalKrullDim X̄_U ≤ n - 1` for `X̄_U = (cmGeometricSchemeTower … q).obj U`. Its
   structure morphism to `Spec F̄` is, by definition (`cmGeometricOverTower_obj_hom`, proved by
   `rfl`), the base change `pullback.snd` of the structure morphism of the chosen representing
   scheme `chosenCMLevelRepresentation … q U` along `cmGeometricFieldMap : Spec F̄ ⟶ Spec F`.
   `hdim` gives `SmoothOfRelativeDimension (n - 1)` for the latter. Mathlib's base change
   instance carries it to the former (`cmGeometricOverTower_smoothOfRelativeDimension`). The
   `weil-conjectures` theorem
   `AlgebraicGeometry.topologicalKrullDim_le_of_smoothOfRelativeDimension`
   (`WeilConjectures/Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean`) then bounds the
   dimension by `n - 1`.
2. **Torsion stages.** For every `r`, the stage `r` of the inverse system
   `cmHarrisGeometricGaloisCohomologyAction … i` has underlying module
   `(EtaleDerivedSections.cohomology X̄_U R i).obj ℒ_r` by definition, where `R` is
   `HarrisCoefficientIntegers K ℓ` and `ℒ_r` is the stage `r` of
   `cmHarrisGeometricCoefficientSystem` for the coefficient prime `m = harrisCoefficientPrime ℓ`.
   `cmHarrisGeometricCoefficientSystem_powSMul_eq_zero` gives `m ^ r • 𝟙 ℒ_r = 0`, and
   `m ^ r ≠ 0` by `harrisCoefficientPrime_ne_zero`. `hcd` is applied with the separably closed
   field `F̄ = AlgebraicClosure F`, the structure morphism of `X̄_U` over it, `d = n - 1` from
   step 1 and `N = m ^ r`. The two finiteness conditions come from the instances
   `cmGeometricOverTower_locallyOfFiniteType` (from the smoothness instance
   `cmGeometricOverTower_smooth` of the Library) and `cmGeometricOverTower_quasiCompact`. The
   latter holds because the chosen representing scheme is H-projective, hence proper
   (`Langlands.AlgebraicGeometry.IsHProjective.isProper`), and quasi-compactness is stable
   under base change. So every stage vanishes in degree `i`.
3. **Limit and base change.** `cmHarrisEllAdicCohomology … i` is the limit of that inverse
   system in the category of Galois actions on `R`-modules.
   `subsingleton_limit_action_V` shows that a limit of actions whose underlying modules are all
   subsingletons has a subsingleton underlying module: the identity of the limit is zero,
   because every projection to a stage is zero. By `cmHarrisLambdaCohomology_V`, the space of
   `cmHarrisLambdaCohomology … λ i` is `K_λ ⊗_R` this limit, and
   `subsingleton_tensorProduct_of_right` shows that a tensor product with a subsingleton right
   factor is a subsingleton.

## Auxiliary declarations

- `subsingleton_limit_action_V`: for `G : J ⥤ Action (ModuleCat R) Γ` with a limit, if every
  `(G.obj j).V` is a subsingleton, so is `(limit G).V`.
- `subsingleton_tensorProduct_of_right`: if `N` is a subsingleton, so is `M ⊗[R] N`.
- `cmGeometricOverTower_obj_hom`: the structure morphism of the geometric level is
  `pullback.snd` of the chosen representing structure morphism along `cmGeometricFieldMap`.
- `cmGeometricOverTower_quasiCompact`, `cmGeometricOverTower_locallyOfFiniteType`: the
  geometric level is of finite type over `F̄`.
- `cmGeometricOverTower_smoothOfRelativeDimension`,
  `topologicalKrullDim_cmGeometricSchemeTower_le`: under `hdim`, `hdiv` and `hn`, the
  geometric level is smooth of relative dimension `n - 1` over `F̄` and has dimension at most
  `n - 1`.

The file sets `backward.isDefEq.respectTransparency false` (and its `.types` variant), as the
Library modules defining the geometric tower do, so that Mathlib's base change instances for
`pullback.snd` apply to the structure morphisms of the Library's admissible bases.
