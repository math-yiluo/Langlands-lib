# The `λ`-adic cohomology over scaled levels compared with the fixed-level `λ`-adic cohomology

The published `cmHarrisScaledLambdaCohomology ... l degree` is a functor of the
scaled level. At a scaled level `X` with level `U` its value is
`K_λ ⊗_R lim_k H^d(X̄_U, W_k)` with an action of `Gal(F̄/F)`. The published
`cmHarrisLambdaCohomology ... U ... l degree` has the same underlying space,
built at the fixed small level `U`. The two Galois actions are defined
through different coefficient diagrams. This module proves that the actions
agree and builds the resulting isomorphisms

`ψ_X : cmHarrisScaledLambdaCohomology(X) ≅ cmHarrisLambdaCohomology(X.level)`

in `Action (ModuleCat K_λ) (Field.absoluteGaloisGroup F)`. It then computes,
for morphisms `f : X ⟶ Y` of scaled levels with the same level, the induced maps
`T(f) = ψ_Y⁻¹ ≫ F(f) ≫ ψ_X` on the fixed-level `λ`-adic cohomology, in the
form of the three hypotheses of the published descent construction
`cmScaledDescent` (module `HarrisTaylorCMScaledDescent`):

- raising the exponent from `n` to `n'` acts by `ℓ ^ (n' - n)`;
- shifting both exponents of a morphism does not change `T`;
- a self-morphism of a scaled level whose transporter lies in the level acts
  as the identity.

The declarations of the main part are in namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. The generic helpers are in
the namespaces listed under "Generic helpers" below.

## Motivation and scope

Harris (1999), *Galois properties of cohomological automorphic forms on
GL(n)*, §4, printed p. 311, defines the `ℓ`-adic sheaf
`W̃ = lim ℒ̃_m ⊗_𝒪 L_ℓ` on the geometric fibre `S̄_K(N)` and its cohomology
`H^{i+j}(S̄_K(N), W̃)`. Proposition 4.10 (printed p. 311) states that, as
`K(N)^{ℓ,p}` varies, the spectral sequences are `GG(A_f^{ℓ,p})`-equivariant.
Printed pp. 312-313 use the `λ`-adic representations of `Gal(F̄/F)` on the
isotypic parts of `H^{n-1}(S̄_K(N), W̃)`. Following Milne, *Étale cohomology*,
Chapter V, §1, printed pp. 163-165, the cohomology of an `ℓ`-adic sheaf is the
limit of the torsion cohomology (p. 164), and one passes to vector spaces by
extension of scalars (pp. 164-165).

In the Library the `λ`-adic cohomology at one small level is
`cmHarrisLambdaCohomology`. Transporters act on the `λ`-adic cohomology over
the scaled levels, `cmHarrisScaledLambdaCohomology`, from the published module
`HarrisTaylorCMScaledGaloisCohomology`. The published descent module turns a
functor `G` on scaled levels, objects `O U` at the small levels,
isomorphisms `ψ X : G.obj (op X) ≅ O X.level`, and the three laws above into a
functor on small levels. This module supplies `ψ` and the laws for
`G = cmHarrisScaledLambdaCohomology` and `O = cmHarrisLambdaCohomology`. It
does not apply the descent, and it formalizes no statement of Harris. The
equivariance under transporters with nontrivial `ℓ`-component is a
construction internal to the Library and is not attributed to Harris.

## Inputs

The binders `E`, `F`, `A`, `D`, `L`, `C`, the named premises `preservation`
through `htor`, `q`, `[Module.Finite ℚ A]`, `K`, `W`, `ρ`, `p`, `existence`,
`geometry` and `hRigid` are those of the published
`HarrisTaylorCMScaledGaloisCohomology`. In particular
`hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity ... U.obj`. Below
`...` abbreviates
`D C preservation composition unitCoherence associativity comparison symmetry
stability square universality dualityNaturality polarizationStability
compatibility h htor q p ρ existence geometry hRigid`, followed by `l degree`
where the declaration takes them. `Galois = AlgebraicClosure F ≃ₐ[F]
AlgebraicClosure F`, `R = HarrisCoefficientIntegers K p`,
`ℓ = harrisCoefficientPrime p`, and `K_λ = FiniteCompletion K l.1` with the
`R`-algebra structure `harrisCoefficientComponentAlgebra K p l`. The
cohomology declarations take the instance binders of the published module: for
every small level `U`, `HasDerivedCategory.{wS}` for the module sheaves over
`R` on the geometric level `X̄_U`, and `HasDerivedCategory.{wR} (ModuleCat.{0} R)`.

Published inputs:

- `HarrisTaylorCMScaledGaloisCohomology`: the scheme diagram
  `cmScaledGeometricGaloisSchemes`, the coefficient diagram
  `cmHarrisScaledGeometricGaloisCoefficientDiagram`, the cohomology action
  diagram `cmHarrisScaledGaloisCohomologyAction`, `cmHarrisScaledLambdaCohomology`
  (`Functor.curry.obj (cmHarrisScaledGaloisCohomologyAction ...) ⋙ lim`
  followed by extension of scalars), and `baseChangeActionFunctor`.
- `HarrisTaylorCMGeometricGaloisCohomology` and `HarrisTaylorCMLambdaCohomology`:
  the fixed-level Galois action `cmHarrisGeometricGaloisCohomologyAction`, with
  `_obj_ρ` and `_map_hom`, and `cmHarrisLambdaCohomology`, the extension of
  scalars of its limit over the stages.
- `HarrisTaylorCMGeometricGaloisCoefficients`: the coefficient comparisons
  `cmGeometricGaloisInverseImageIso` for `g_σ ≫ π_U = π_U`, with
  `cmGeometricGaloisInverseImageIso_one` and
  `cmHarrisGeometricCoefficientGaloisIso_hom_app`.
- `HarrisTaylorCMLevelTransport` and `HarrisTaylorCMLevelTransportLaws`: the
  transport maps `cmHarrisTransportSheafMap`, the stage transitions
  `cmHarrisStageTransportMap`, the laws `cmHarrisTransportSheafMap_id_le`,
  `cmHarrisTransportSheafMap_raise` (`ℓ ^ (n' - n)` times the stage
  transition) and `cmHarrisTransportSheafMap_eq_of_mem`, and
  `cmSchemeTower_map_eq_id_of_mem`.
- `HarrisTaylorCMScaledLevels`: `CMScaledLevel`, `CMScaledLevel.raise` and
  `CMScaledLevel.Hom.shift`.
- `HarrisTaylorCMScaledDescent`: `cmScaledTransport`,
  `cmScaledTransport_comp`, and the hypotheses `CMScaledTransportRaise`,
  `CMScaledTransportShift` and `CMScaledTransportLevelTrivial`.
- `HarrisCoefficientPrimeValuation`: `harrisCoefficientPrime_ne_zero_completion`
  (`ℓ ≠ 0` in `K_λ`).
- Generic Library modules: `EtaleCoefficientDiagramPullback`
  (`squareInverseImageMap_base_id`, `projectionInverseImageIso_congr_top`),
  `EtaleInverseImageRestrictionCoherence` (`inverseImageIsoRestriction_congr`,
  `inverseImageIsoRestriction_id`), `EtaleDerivedSheafCoherence`
  (`cohomologyPullback_id`), `EtaleGeometricCoefficientPullback`
  (`cohomologyPullbackWithCoefficients`) and `EtaleGeometricActionDiagram`
  (`CoefficientDiagram.cohomologyAction_obj_ρ` and `_map_hom`).

## Generic helpers

- `CategoryTheory.injectiveResolutions_additive`: the functor
  `injectiveResolutions C` is additive. The descents of `f + g` and of `f` plus
  `g` lift the same morphism, so they are homotopic
  (`InjectiveResolution.descHomotopy`).
- `CategoryTheory.Functor.rightDerivedToHomotopyCategory_additive` proves
  additivity of the homotopy-category-valued construction. Additivity of
  `F.rightDerived n` reuses the existing
  `Langlands.AlgebraicGeometry.Modules.CechResolution.rightDerived_additive`
  instance from [RightDerivedAdditive](../../Cohomology/RightDerivedAdditive.md).
- `Langlands.Geometry.EtaleDerivedSections.cohomology_additive`: small étale
  cohomology `cohomology X R n` is additive.
- In `Langlands.Geometry.EtaleDerivedGlobalPullback`:
  `cohomologyPullbackWithCoefficients_congr` (for `e : f = f'`, pullback along
  `f` with coefficient map `(inverseImageCongr e).hom.app F ≫ α` is pullback
  along `f'` with `α`), `cohomologyPullbackWithCoefficients_id` (along `𝟙 X`,
  with coefficient map `(inverseImageId).hom.app F ≫ β` it is the cohomology of
  `β`), and `cohomologyPullbackWithCoefficients_nsmul` (it commutes with
  `n • ·` in the coefficient map).
- `Langlands.Geometry.EtaleInverseImage.inverseImageIsoRestriction_restrictionCongr_id`
  (with `@[reassoc]`): for an étale `φ : X ⟶ X` with `e : φ = 𝟙 X`, the
  comparison of inverse image with restriction followed by the restriction
  comparisons for `e` and for the identity is
  `(inverseImageCongr e).hom.app M ≫ (inverseImageId).hom.app M`.
- `Langlands.Shimura.LatticeGaloisRepresentation.baseChangeActionFunctor_additive`:
  extension of scalars of Galois actions is additive.
- `CategoryTheory.Limits.lim_map_nsmul_id`: `lim.map (n • 𝟙 F) = n • 𝟙 (lim.obj F)`.

## Main part

### Tower maps and coefficient transitions

- The published `cmGeometricSchemeTower_map_eq_id_of_mem` is reused: the geometric
  tower map of a
  transporter `b : U ⟶ U` whose element lies in `U` is the identity. It is the
  base change to `F̄` of `cmSchemeTower_map_eq_id_of_mem`.
- `cmScaledGaloisArrow D p ρ f κ σ` (an `abbrev`): the arrow `((f.op, κ), σ)`
  of the index category of scaled levels, stages and Galois elements.
- `cmScaledGeometricGaloisSchemes_map_sameLevel`: for `f : ⟨U, s⟩ ⟶ ⟨U, s'⟩`
  whose geometric tower map is the identity, the scheme map of
  `((f, κ), σ)` is the Galois map `g_σ`.
- `cmHarrisScaledGeometricGaloisCoefficientDiagram_map_eq` (`rfl`): the
  transition of the scaled geometric coefficient diagram along an arrow `a`,
  unfolded as the square comparison of inverse images followed by the inverse
  image along `π` of the comparison of inverse image with restriction and the
  transport map.
- `cmHarrisScaledGeometricGaloisCoefficientDiagram_map_sameLevel`: let
  `f : ⟨U, s⟩ ⟶ ⟨U, s'⟩` have identity tower maps, and let its transport maps
  be `c` times the stage transitions, for a natural number `c`. Then the
  transition along `((f, κ), σ)` is `c` times the identification of inverse
  images along the equal maps `g_σ ≫ T̄(f) = g_σ`, followed by the Galois
  comparison `(cmGeometricGaloisInverseImageIso U σ).hom` and the inverse image
  of the stage transition `κ`.

### The stage cohomology at a level

- `cmHarrisGeometricStageCohomology ... degree U k`: the module
  `H^d(X̄_U, W_k)`, that is `(EtaleDerivedSections.cohomology X̄_U R
  degree).obj ((cmHarrisGeometricCoefficientSystem ...).obj k)` for the
  geometric coefficient system at the level `U`.
- `cmHarrisGeometricStageCohomologyMap ... degree U κ`: for `κ : k ⟶ k'`, the
  map `H^d(X̄_U, W_k) ⟶ H^d(X̄_U, W_k')` of the stage transition, that is the
  map of `(cmHarrisGeometricCoefficientSystem ...).map κ` under the same
  cohomology functor.

### Galois actions and level maps on the stage cohomology

- `cmHarrisScaledGaloisCohomologyAction_obj_ρ` and `_map_hom`: the Galois
  action at `(X, k)` and the map of an arrow of scaled levels and stages, as
  cohomological pullbacks with coefficients. They specialize the generic
  `CoefficientDiagram.cohomologyAction_obj_ρ` and `_map_hom` to the
  coefficient diagram `cmHarrisScaledGeometricGaloisCoefficientDiagram` written
  with the twice eta-expanded premise `preservation` (see "Lean notes"), and
  pass to the stated form by `Eq.ndrec` along `rfl`. For `_map_hom` the
  identity arrow of the one-object Galois category is first written as the
  arrow of `(1 : Galois)`.
- `cmHarrisScaledGaloisCohomologyAction_obj_ρ_eq`: at every scaled level `X`,
  stage `k` and `σ`, the action of `σ` on `H^d(X̄_U, W_k)` over scaled levels
  equals the action at the level `U` from
  `cmHarrisGeometricGaloisCohomologyAction`. The equation is stated in the
  type of endomorphisms of `H^d(X̄_U, W_k)`. The proof applies the previous
  lemma to `f = 𝟙 X` and `c = 1`, using `cmHarrisTransportSheafMap_id_le`, and
  then `cohomologyPullbackWithCoefficients_congr`.
- `cmHarrisScaledGaloisCohomologyAction_map_sameLevel`: under the same
  hypotheses on `f`, the map of `(f, κ)` on the stage cohomology is
  `c • (cohomology ...).map ((cmHarrisGeometricCoefficientSystem ...).map κ)`,
  using `cmGeometricGaloisInverseImageIso_one`,
  `cohomologyPullbackWithCoefficients_nsmul` and
  `cohomologyPullbackWithCoefficients_id`.
- `cmHarrisScaledGaloisCohomologyAction_map_id_prod_hom ... degree Z κ`: at a
  scaled level `Z`, for `κ : k ⟶ k'`, the map of `((𝟙 Z).op, κ)` on the stage
  cohomology is `cmHarrisGeometricStageCohomologyMap ... degree Z.level κ`.
  The equation is stated with `@Eq` in the type of maps from
  `cmHarrisGeometricStageCohomology ... degree Z.level k` to the same at `k'`,
  with the premise passed as `@preservation`. The proof applies
  `_map_sameLevel` at `⟨Z.level, Z.scale⟩` to the identity, `c = 1`, using
  `cmHarrisTransportSheafMap_id_le`, and transports the result along
  `rfl : ⟨Z.level, Z.scale⟩ = Z`.

### The identifications

Below, `N_X` is `cmHarrisScaledStageNatIso D C @preservation ... degree X`.

- `cmHarrisScaledStageIso ... degree X k`: the isomorphism in
  `Action (ModuleCat R) Galois` from the scaled-level action at `(X, k)` to the
  fixed-level action at stage `k` of `X.level`. Its underlying map is the
  identity of `H^d(X̄_U, W_k)`. It is equivariant by `_obj_ρ_eq`.
- `cmHarrisScaledStageNatIso ... degree X`: the natural isomorphism, in the
  stage, from `(Functor.curry.obj (cmHarrisScaledGaloisCohomologyAction ...
  degree)).obj (op X)` to `cmHarrisGeometricGaloisCohomologyAction ... X.level
  ... degree`. Its components are `cmHarrisScaledStageIso D C @preservation ...
  degree X k`: the premise is passed as `@preservation`, which is definitionally
  equal to the eta-expanded form that `preservation` elaborates to. Naturality
  is `_map_id_prod_hom` at `X`, compared with
  `cmHarrisGeometricGaloisCohomologyAction_map_hom`.
- `cmHarrisScaledStageNatIso_hom_app_hom` and `_inv_app_hom` (`rfl`): the
  underlying maps of the components of `N_X` and `N_X⁻¹` are identities. The
  statements are `@Eq (H^d(X̄_U, W_k) ⟶ H^d(X̄_U, W_k)) ((N_X).hom.app k).hom
  (𝟙 _)` and the same with `inv`.
- `cmHarrisScaledStageNatIso_conj_app_hom`: for `f : X ⟶ Y`, the stage-`k`
  component of `N_Y⁻¹ ≫ (curry ...).map f.op ≫ N_X` has the underlying map of
  `(f.op, 𝟙 k)`.
- `cmHarrisScaledStageNatIso_conj_sameLevel`: for `f : ⟨U, s⟩ ⟶ ⟨U, s'⟩` with
  identity tower maps and transport maps `c` times the stage transitions,
  `N_{⟨U, s'⟩}⁻¹ ≫ (curry ...).map f.op ≫ N_{⟨U, s⟩} = c • 𝟙`.

### The stage diagrams

- `cmHarrisScaledStageDiagrams ... degree`: the functor
  `Functor.curry.obj (cmHarrisScaledGaloisCohomologyAction ... degree)` of the
  scaled level, whose value at `X` is the diagram of the cohomology actions at
  the stages over `X`.
- `cmHarrisScaledStageDiagram ... degree X`: its value
  `(cmHarrisScaledStageDiagrams ... degree).obj (op X)`.
- `cmHarrisScaledStageDiagramIso ... degree X`: the identification
  `cmHarrisScaledStageNatIso ... degree X`, with the type
  `cmHarrisScaledStageDiagram D C @preservation ... degree X ≅
  cmHarrisGeometricGaloisCohomologyAction D C @preservation ... X.level ...
  degree`.

### The identifications of the `λ`-adic cohomology

Below, `Λ_* = baseChangeActionFunctor (K := F) (O := R) (L := K_λ)` is the
extension of scalars from `R` to `K_λ`, and `lim` is the limit functor on
diagrams `ℕᵒᵖ ⥤ Action (ModuleCat R) (Field.absoluteGaloisGroup F)`, with the
ring structure of `R` written as `CommRing.toRing` of `Pi.commRing`. These are
the functors that `cmHarrisScaledLambdaCohomology` and
`cmHarrisLambdaCohomology` apply.

- `cmHarrisScaledLambdaComparison ... l degree X`: the isomorphism `ψ_X` from
  `(cmHarrisScaledLambdaCohomology ... l degree).obj (op X)` to
  `cmHarrisLambdaCohomology ... X.level ... l degree`. Its value is
  `Λ_*.mapIso (lim.mapIso (cmHarrisScaledStageDiagramIso ... degree X))`, with
  the source and target objects of both `mapIso` given explicitly as limits of
  `cmHarrisScaledStageDiagram ... degree X` and of the fixed-level diagram.
  Unfolding `cmHarrisScaledStageDiagramIso` shows that the value is
  definitionally equal to `baseChangeActionFunctor.mapIso (lim.mapIso
  (cmHarrisScaledStageNatIso ... degree X))`.
- `cmHarrisScaledLambdaCohomology_map` (`rfl`): for `f : X ⟶ Y`,
  `(cmHarrisScaledLambdaCohomology ... l degree).map f.op =
  Λ_*.map (lim.map ((cmHarrisScaledStageDiagrams D C P₂ ... degree).map
  f.op))`, where `P₂` is the twice eta-expanded premise (see "Lean notes").
- `cmHarrisScaledLambdaComparison_hom` and `_inv` (`rfl`): writing
  `ψ = cmHarrisScaledLambdaComparison D C @preservation ... l degree`,
  `(ψ X).hom = Λ_*.map (lim.map (cmHarrisScaledStageDiagramIso ... degree
  X).hom)`, and the same with `inv`.

### The transport maps and the three laws

Write `T(f) = cmScaledTransport D ρ p G O ψ f = (ψ Y).inv ≫ G.map f.op ≫
(ψ X).hom` for `G = cmHarrisScaledLambdaCohomology ... l degree`,
`O = fun U => cmHarrisLambdaCohomology ... U ... l degree` and
`ψ = cmHarrisScaledLambdaComparison D C @preservation ... l degree`. All the
statements below use this `ψ`, and `N_X` as in "The identifications".

- `cmScaledTransport_cmHarrisScaledLambdaComparison`: `T(f)` is
  `baseChangeActionFunctor.map (lim.map (N_Y⁻¹ ≫ (curry ...).map f.op ≫ N_X))`.
  The proof first rewrites `T(f)` with `cmScaledTransport`, `_hom`, `_inv`,
  `cmHarrisScaledLambdaCohomology_map` and `Functor.map_comp` into
  `Λ_*.map (lim.map (I_Y⁻¹ ≫ (cmHarrisScaledStageDiagrams D C P₂ ...).map f.op
  ≫ I_X))`, with `I_X = cmHarrisScaledStageDiagramIso ... degree X`. It then
  passes to the stated form by `Eq.ndrec` along `rfl : P₂ = @preservation`, for
  the motive that writes the right-hand side with `cmHarrisScaledStageNatIso`
  and `Functor.curry.obj (cmHarrisScaledGaloisCohomologyAction ...)` at the
  premise `π`.
- `baseChangeActionFunctor_lim_map_eq_nsmul_id ... M a c ha`: for a diagram
  `M : ℕᵒᵖ ⥤ Action (ModuleCat R) (Field.absoluteGaloisGroup F)` and
  `a : M ⟶ M` with `a = c • 𝟙 M`, `Λ_*.map (lim.map a) = (c : K_λ) • 𝟙`. The
  proof uses `lim_map_nsmul_id` and the additivity of extension of scalars.
- `cmScaledTransport_cmHarrisScaledLambdaComparison_of_conj`: if
  `N_{⟨U, s'⟩}⁻¹ ≫ (curry ...).map f.op ≫ N_{⟨U, s⟩} = c • 𝟙`, then
  `T(f) = (c : K_λ) • 𝟙`. The proof composes the previous transport formula
  with `baseChangeActionFunctor_lim_map_eq_nsmul_id` for the fixed-level
  diagram at `U`.
- `cmHarrisScaledLambdaComparison_raise ... l degree :
  CMScaledTransportRaise D ρ p K_λ G O ψ`: `T(CMScaledLevel.raise U h) =
  (ℓ : K_λ) ^ (n' - n) • 𝟙` for `h : n ≤ n'`. It follows from
  `cmHarrisTransportSheafMap_raise` and `_conj_sameLevel` with
  `c = ℓ ^ (n' - n)`.
- `cmHarrisScaledLambdaComparison_levelTrivial ... l degree :
  CMScaledTransportLevelTrivial D ρ p G O ψ`: if the transporter of
  `f : Y ⟶ Y` lies in `Y.level`, then `T(f) = 𝟙`. It follows from
  `cmSchemeTower_map_eq_id_of_mem`, `cmGeometricSchemeTower_map_eq_id_of_mem`,
  `cmHarrisTransportSheafMap_eq_of_mem` and `_conj_sameLevel` with `c = 1`.
- `cmScaledTransportShift_of_raise`: for any preadditive category `𝒞` that is
  linear over a field `Λ`, any functor `G : (CMScaledLevel D ρ p)ᵒᵖ ⥤ 𝒞`,
  objects `O` and isomorphisms `ψ X : G.obj (op X) ≅ O X.level`, if
  `(ℓ : Λ) ≠ 0` and `CMScaledTransportRaise D ρ p Λ G O ψ` holds, then
  `CMScaledTransportShift D ρ p G O ψ` holds. The morphisms
  `raise ≫ shift f k` and `f ≫ raise` are equal, so by `cmScaledTransport_comp`
  and the raise law `ℓ ^ k • T(shift f k) = ℓ ^ k • T(f)`. Then `ℓ ^ k ≠ 0` in
  `Λ` cancels the factor.
- `cmHarrisScaledLambdaComparison_shift ... l degree :
  CMScaledTransportShift D ρ p G O ψ`: `T(CMScaledLevel.Hom.shift f k) = T(f)`.
  The proof does not use a separate law for shifts: it is
  `cmScaledTransportShift_of_raise` applied to the raise law and to
  `harrisCoefficientPrime_ne_zero_completion` (`ℓ ≠ 0` in the field `K_λ`).

## Lean notes

The module sets `maxHeartbeats` to 400,000 for the whole file. It uses the
options `backward.isDefEq.respectTransparency false`,
`backward.isDefEq.respectTransparency.types false` and
`backward.defeqAttrib.useBackward true`, as the published modules it builds on
do, together with `quotPrecheck false` for its local notations and
`autoImplicit false`. The local notations that pass named arguments or name
later variables are declared under `set_option hygiene false`. The
unused-variables linter is switched off for
`cmHarrisScaledGeometricGaloisCoefficientDiagram_map_eq` only: its instance
binder `hE` is used implicitly by the statement and passed by name at the call
site. The stage objects of the scaled and fixed-level actions are
definitionally equal, but checking that by unfolding is very expensive. The
equivariance proofs therefore state their equations with `@Eq` in the type of
maps of `H^d(X̄_U, W_k)` and compare Galois actions through the proved
equations above, not by `rfl`.

The premise `preservation : pullbackTensorComparisonIsIsoStatement` is a
proposition `∀ {X Y} (f : X ⟶ Y), ...` with implicit binders. Written as an
argument, `preservation` elaborates to its eta-expansion
`fun {X Y} => preservation (X := X) (Y := Y)`; written `@preservation`, it is the
variable itself. Unfolding a definition that was applied to one of these forms
expands it once more, so `cmHarrisScaledLambdaCohomology` unfolds to the stage
diagrams at the twice eta-expanded premise `P₂ = fun {X Y} => (fun {X Y} =>
@preservation X Y) (X := X) (Y := Y)` (the local notation `pres₂`). All these
forms are definitionally equal by eta. Where the module does not simply write
`preservation`, it uses the following forms:

- `@preservation` in the components of `cmHarrisScaledStageNatIso`, in
  `cmHarrisScaledGaloisCohomologyAction_map_id_prod_hom`, in `N_X` in
  `cmHarrisScaledStageNatIso_hom_app_hom`, `_inv_app_hom`, `_conj_app_hom` and
  `_conj_sameLevel`, in the type of `cmHarrisScaledStageDiagramIso`, and in
  `ψ` in `cmHarrisScaledLambdaComparison_hom`, `_inv` and the statements of the
  transport section;
- `P₂` in `cmHarrisScaledLambdaCohomology_map`, in the first step of the
  transport formula, and in the specializations behind `_obj_ρ` and
  `_map_hom`.

The value of `cmHarrisScaledLambdaComparison` and the right-hand sides of
`cmHarrisScaledLambdaComparison_hom` and `_inv` write `preservation`.

The proofs move between the forms by `Eq.ndrec` along `rfl`, with the motive
abstracting the premise.

## Provenance

This module is a derived construction. It identifies two Library
implementations of the `λ`-adic cohomology of the geometric fibre with
coefficients in Harris's `ℓ`-adic sheaf `W̃` (Harris 1999, printed
pp. 311-313; Milne, Chapter V, §1, printed pp. 163-165): the one over scaled
levels, on which transporters act, and the one at a fixed small level. It
computes the action of the morphisms between scaled levels with the same
level. The scaled levels, the transport maps and their laws, the descent
hypotheses and both cohomology objects are the Library's. The comparison
isomorphisms and the three laws are internal to the Library. The generic
helpers use standard additivity and limit identities. Additivity of
right derived functors reuses the published `rightDerived_additive` instance;
the geometric tower identity for level elements reuses
`cmGeometricSchemeTower_map_eq_id_of_mem` from
[HarrisTaylorCMGeometricLevelCosets](HarrisTaylorCMGeometricLevelCosets.md).
The remaining helpers provide the comparisons in the forms used here.
