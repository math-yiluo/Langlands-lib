import Langlands.Shimura.PEL.HarrisKottwitzGeometricModelTransition
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientExtension
import Langlands.Geometry.EtaleInverseImageTrivialFactors
import Langlands.Geometry.EtaleInverseImageCoherence
import Langlands.Shimura.PEL.HarrisKottwitzTraceSpecialization

/-! # Reverse coefficient maps over models

A reverse coefficient map `r : SV ⟶ T^* SU` on generic fibres, read through comparisons
`jV^* 𝓜V ≅ SV` and `jU^* 𝓜U ≅ SU` with sheaves on models, determines a map
`jV^* 𝓜V ⟶ jV^* Ψ^* 𝓜U` for a model `Ψ` of `T`. If a model map `δ : 𝓜V ⟶ Ψ^* 𝓜U` restricts to
it, then the inverse image of `r` along geometric projections agrees with the inverse image of
`δ` (`geometricModelReverse_coefficients`). For a normal inclusion of levels of the Harris CM
tower with coefficient models at a finite place, such a `δ` is `cmHarrisModelReverseMap`, which
exists because maps into finite locally constant sheaves on a smooth trait model lift from the
generic fibre (`cmHarrisModelReverseMap_geometric`). -/

noncomputable section

universe u

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Reverse

variable {MV MU UV UU VV VU : Scheme.{u}} {R : Type u} [CommRing R]
  {Ψ : MV ⟶ MU} {T : UV ⟶ UU} {jV : UV ⟶ MV} {jU : UU ⟶ MU} (hA : jV ≫ Ψ = T ≫ jU)
  {Tbar : VV ⟶ VU} {πV : VV ⟶ UV} {πU : VU ⟶ UU} (hT : πV ≫ T = Tbar ≫ πU)
  {𝓜V : ModuleSheaf MV R} {𝓜U : ModuleSheaf MU R} {SV : ModuleSheaf UV R}
  {SU : ModuleSheaf UU R}
  (eV : (inverseImage jV R).obj 𝓜V ≅ SV) (eU : (inverseImage jU R).obj 𝓜U ≅ SU)
  (r : SV ⟶ (inverseImage T R).obj SU) (δ : 𝓜V ⟶ (inverseImage Ψ R).obj 𝓜U)

/-- Two composites of inverse-image comparisons through equal composite morphisms agree. -/
theorem projectionInverseImageIso_hom_inv_congr {X Y₁ Y₂ Z : Scheme.{u}} (f₁ : Y₁ ⟶ X)
    (f₂ : Y₂ ⟶ X) (g₁ : Z ⟶ Y₁) (g₂ : Z ⟶ Y₂) {h h' : Z ⟶ X} (e : h = h')
    (w₁ : g₁ ≫ f₁ = h) (w₂ : g₂ ≫ f₂ = h) (w₁' : g₁ ≫ f₁ = h') (w₂' : g₂ ≫ f₂ = h')
    (M : ModuleSheaf X R) :
    (projectionInverseImageIso R f₁ h g₁ w₁).hom.app M ≫
        (projectionInverseImageIso R f₂ h g₂ w₂).inv.app M =
      (projectionInverseImageIso R f₁ h' g₁ w₁').hom.app M ≫
        (projectionInverseImageIso R f₂ h' g₂ w₂').inv.app M := by
  subst e
  rfl

/-- The generic map determined by a reverse map `r : SV ⟶ T^* SU` on generic fibres: through
`eV : jV^* 𝓜V ≅ SV` and `eU : jU^* 𝓜U ≅ SU` and the square `jV ≫ Ψ = T ≫ jU`, it is the map
`jV^* 𝓜V ⟶ jV^* Ψ^* 𝓜U` given by `eV`, then `r`, then `T^*` of the inverse of `eU`, then the
comparisons `T^* jU^* 𝓜U ≅ (T ≫ jU)^* 𝓜U ≅ jV^* Ψ^* 𝓜U`. -/
def modelGenericReverse : (inverseImage jV R).obj 𝓜V ⟶ (inverseImage jV R).obj
    ((inverseImage Ψ R).obj 𝓜U) :=
  eV.hom ≫ r ≫ (inverseImage T R).map eU.inv ≫
    (projectionInverseImageIso R jU (T ≫ jU) T rfl).hom.app 𝓜U ≫
    (projectionInverseImageIso R Ψ (T ≫ jU) jV hA).inv.app 𝓜U

include hA hT in
/-- **Geometric reverse maps over models.** Let `δ : 𝓜V ⟶ Ψ^* 𝓜U` be a map of model sheaves
whose restriction along `jV` is the generic map `modelGenericReverse hA eV eU r` of a reverse
map `r : SV ⟶ T^* SU`. Then the geometric reverse map `πV^* r` followed by the inverse
square comparison agrees, under the comparisons `πV^* SV ≅ (πV ≫ jV)^* 𝓜V` and
`πU^* SU ≅ (πU ≫ jU)^* 𝓜U`, with `(πV ≫ jV)^* δ` followed by the inverse square comparison of
`(πV ≫ jV) ≫ Ψ = π' ≫ πU ≫ jU`, for any `π'` equal to `T̄`. -/
theorem geometricModelReverse_coefficients {π' : VV ⟶ VU} (e : Tbar = π')
    (hw : (πV ≫ jV) ≫ Ψ = π' ≫ πU ≫ jU)
    (hδ : (inverseImage jV R).map δ = modelGenericReverse hA eV eU r) :
    (inverseImage πV R).map r ≫ (squareInverseImageIso R πU πV T Tbar hT SU).inv ≫
        (inverseImage Tbar R).map (geometricModelComparison πU jU eU).hom ≫
        (inverseImageCongr R e).hom.app _ =
      (geometricModelComparison πV jV eV).hom ≫ (inverseImage (πV ≫ jV) R).map δ ≫
        (squareInverseImageIso R (πU ≫ jU) (πV ≫ jV) Ψ π' hw 𝓜U).inv := by
  subst e
  have hg := geometricModel_comm hA hT
  have hcoh := squareInverseImageMap_eq_model hA hT hg 𝓜U
  have hqδ : (inverseImage (πV ≫ jV) R).map δ =
      (projectionInverseImageIso R jV (πV ≫ jV) πV rfl).inv.app 𝓜V ≫
        (inverseImage πV R).map ((inverseImage jV R).map δ) ≫
          (projectionInverseImageIso R jV (πV ≫ jV) πV rfl).hom.app
            ((inverseImage Ψ R).obj 𝓜U) := by
    have hn := (projectionInverseImageIso R jV (πV ≫ jV) πV rfl).hom.naturality δ
    dsimp only [Functor.comp_map] at hn
    rw [hn, Iso.inv_hom_id_app_assoc]
  have hnat := squareInverseImageMap_naturality R πU πV T Tbar hT eU.inv
  have hsq : (squareInverseImageIso R πU πV T Tbar hT SU).inv ≫
      (inverseImage Tbar R).map ((inverseImage πU R).map eU.inv) =
        (inverseImage πV R).map ((inverseImage T R).map eU.inv) ≫
          (squareInverseImageIso R πU πV T Tbar hT ((inverseImage jU R).obj 𝓜U)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, squareInverseImageIso_hom, ← hnat,
      Category.assoc, ← squareInverseImageIso_hom, Iso.hom_inv_id, Category.comp_id]
  have hkey : (squareInverseImageIso R πU πV T Tbar hT ((inverseImage jU R).obj 𝓜U)).inv ≫
      (inverseImage Tbar R).map
        ((projectionInverseImageIso R jU (πU ≫ jU) πU rfl).hom.app 𝓜U) =
      (inverseImage πV R).map ((projectionInverseImageIso R jU (T ≫ jU) T rfl).hom.app 𝓜U) ≫
        (inverseImage πV R).map ((projectionInverseImageIso R Ψ (T ≫ jU) jV hA).inv.app 𝓜U) ≫
        (projectionInverseImageIso R jV (πV ≫ jV) πV rfl).hom.app ((inverseImage Ψ R).obj 𝓜U) ≫
        (squareInverseImageIso R (πU ≫ jU) (πV ≫ jV) Ψ Tbar hw 𝓜U).inv := by
    rw [Iso.inv_comp_eq, squareInverseImageIso_hom, ← hcoh]
    have hc := projectionInverseImageIso_hom_inv_congr Ψ (πU ≫ jU) (πV ≫ jV) Tbar hw.symm hw
      rfl rfl hw.symm 𝓜U
    simp only [squareInverseImageIso, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Iso.app_inv,
      Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc (inverseImage πV R)
        ((projectionInverseImageIso R jU (T ≫ jU) T rfl).inv.app 𝓜U),
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← CategoryTheory.Functor.map_comp_assoc (inverseImage πV R)
        ((projectionInverseImageIso R Ψ (T ≫ jU) jV hA).hom.app 𝓜U),
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, hc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    geometricModelComparison_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hsq, hkey, hqδ, hδ, modelGenericReverse]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (inverseImage πV R) eV.inv eV.hom,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Reverse

end Langlands.Shimura.PEL.HarrisKottwitz

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D)


local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "πU" U:max => (cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).app U
local notation "geometricOver" U:max => (cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

variable (v : Global.FinitePlace F)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricOverTower" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "projection" => cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "normalTorsor" U:max V:max hVU:max =>
  cmGeometricNormalEtaleAction_of_dominantCriterion D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U V hVU existence geometry
    (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}
local notation "normalTorsorProp" U:max V:max hVU:max =>
  cmGeometricNormalEtaleAction_isFiniteGeometricTorsor_of_dominantCriterion D C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q U V hVU
    existence geometry (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

attribute [local instance] CMHarrisCoefficientModel.smooth CMHarrisCoefficientModel.proper

open Langlands.Geometry.EtaleTorsorTrace

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "geometricGaloisSchemes" => cmScaledGeometricGaloisSchemes D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ
local notation "galoisProjection" => cmScaledGeometricGaloisProjection D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ
local notation "inclusionArrow" hVU:max s:max e:max he:max k:max =>
  cmScaledGaloisArrow D ℓ ρ (cmScaledInclusion D ρ ℓ hVU s e he) (𝟙 k) (1 : Galois)
local notation "reverseMap" => cmHarrisReverseSheafMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ
local notation "modelTorsor" => cmHarrisModelNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ
local notation "eπ" => (cmScaledGeometricGaloisSchemes_map_inclusion D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ hVU e e he k).trans
    (cmGeometricNormalEtaleAction_proj D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid U V hVU).symm

/-- The generic reverse coefficient map of an inclusion `V ≤ U` at stage `k`, read on the
generic fibre of the coefficient model `MV` through a model `Ψ` of the inclusion: the reverse
transport map `cmHarrisReverseSheafMap` followed by the inverse restriction comparison, as in
`cmHarrisGeometricReverseMap`, then turned into a map `jV^* 𝓜V_k ⟶ jV^* Ψ^* 𝓜U_k` by
`modelGenericReverse`. -/
def cmHarrisModelGenericReverse (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e) (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion) :
    (inverseImage MV.genericInclusion Rcoeff).obj (MV.coefficients.obj k) ⟶
      (inverseImage MV.genericInclusion Rcoeff).obj
        ((inverseImage Ψ Rcoeff).obj (MU.coefficients.obj k)) :=
  haveI := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    hVU ℓ ρ
  modelGenericReverse hΨg (MV.genericComparison.app k) (MU.genericComparison.app k)
    (reverseMap hVU e e he k.unop ((schemes).map (smallCMInclusion D hVU)) rfl ≫
      (inverseImageIsoRestriction ((schemes).map (smallCMInclusion D hVU)) Rcoeff).inv.app
        ((systemAt U).obj k))

private theorem cmHarrisModelReverse_lift (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e) (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion) :
    ∃ δ : MV.coefficients.obj k ⟶ (inverseImage Ψ Rcoeff).obj (MU.coefficients.obj k),
      (inverseImage MV.genericInclusion Rcoeff).map δ =
        cmHarrisModelGenericReverse D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e
          he k MU MV Ψ hΨg :=
  (inverseImage_map_bijective_of_smoothTrait (levelOver V).hom
    MV.model.hom MV.genericInclusion
    (cmHarrisCoefficientModel_traitPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV)
    ((MU.finiteLocallyConstant k).inverseImage Ψ)).2 _

/-- **The model reverse map.** For an inclusion `V ≤ U` of levels with coefficient models `MU`,
`MV` at `v` and a model `Ψ : MV ⟶ MU` of the inclusion, the map `δ : 𝓜V_k ⟶ Ψ^* 𝓜U_k` of
stage-`k` model coefficients whose restriction to the generic fibre of `MV` is the generic
reverse map `cmHarrisModelGenericReverse`, chosen by `inverseImage_map_bijective_of_smoothTrait`:
`MV` is smooth over the trait and `Ψ^* 𝓜U_k` is finite locally constant, so restriction to the
generic fibre is a bijection on such maps. -/
def cmHarrisModelReverseMap (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e) (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion) :
    MV.coefficients.obj k ⟶ (inverseImage Ψ Rcoeff).obj (MU.coefficients.obj k) :=
  (cmHarrisModelReverse_lift D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he k MU MV Ψ hΨg).choose

/-- On the generic fibre of `MV`, the model reverse map is the generic reverse map. -/
theorem inverseImage_cmHarrisModelReverseMap (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e) (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion) :
    (inverseImage MV.genericInclusion Rcoeff).map
        (cmHarrisModelReverseMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e
          he k MU MV Ψ hΨg) =
      cmHarrisModelGenericReverse D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e
        he k MU MV Ψ hΨg :=
  (cmHarrisModelReverse_lift D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he k MU MV Ψ hΨg).choose_spec

/-- **The model reverse map restricts to the geometric reverse map.** Let `V ≤ U` be a normal
inclusion of levels with coefficient models `MU`, `MV` at `v`, let `Ψ : MV ⟶ MU` be a finite
étale model of the inclusion, and let `φ γ` be endomorphisms of `MV` over `Ψ` that model the
deck transformations. Then the model reverse map `cmHarrisModelReverseMap` satisfies the
hypothesis `hδ` of `cmHarrisNormalStageTrace_specialization`: on geometric generic fibres,
through the generic comparisons of the models, it induces the geometric reverse coefficient map
`cmHarrisGeometricReverseMap` of the inclusion. -/
theorem cmHarrisModelReverseMap_geometric (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e) (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
    (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
    (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
    (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
    (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
      (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion) :
    haveI := cmSchemeTower_map_inclusion_etale D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
      hVU ℓ ρ;
    cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid hVU e e he
        k.unop ≫
      (inverseImage ((geometricGaloisSchemes).map (inclusionArrow hVU e e he k)).unop
        Rcoeff).map
        (geometricModelComparison (πU U) MU.genericInclusion (MU.genericComparison.app k)).hom ≫
      (inverseImageCongr Rcoeff (eπ)).hom.app _ =
    (geometricModelComparison (πU V) MV.genericInclusion (MV.genericComparison.app k)).hom ≫
      squareReverse (modelTorsor) (normalTorsor U V hVU) Rcoeff
        (cmHarrisModelNormal_geometricSquare D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU
          MV Ψ hVU hΨg)
        (cmHarrisModelReverseMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e
          he k MU MV Ψ hΨg) := by
  have hδ := inverseImage_cmHarrisModelReverseMap D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he k
    MU MV Ψ hΨg
  obtain ⟨k₀⟩ := k
  have := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    hVU ℓ ρ
  have hT : (πU V) ≫ (schemes).map (smallCMInclusion D hVU) =
      ((geometricGaloisSchemes).map (inclusionArrow hVU e e he (op k₀))).unop ≫ (πU U) :=
    diagramProjection_square (galoisProjection) (inclusionArrow hVU e e he (op k₀))
  have key := geometricModelReverse_coefficients hΨg hT
    (MV.genericComparison.app (op k₀)) (MU.genericComparison.app (op k₀)) _ _
    ((cmScaledGeometricGaloisSchemes_map_inclusion D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ hVU e e he (op k₀)).trans
      (cmGeometricNormalEtaleAction_proj D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q existence geometry hRigid U V hVU).symm)
    (cmHarrisModelNormal_geometricSquare D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU
      MV Ψ hVU hΨg) hδ
  delta cmHarrisGeometricReverseMap squareReverse
  exact (Category.assoc _ _ _).trans key

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
