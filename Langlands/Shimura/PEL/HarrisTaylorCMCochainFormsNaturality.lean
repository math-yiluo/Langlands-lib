import Langlands.Shimura.PEL.HarrisTaylorCMCochainForms
import Langlands.Shimura.PEL.HarrisTaylorCMNaturalRelativeComparison
import Langlands.Representation.Archimedean.RelativeCohomologyRestrictionNaturality

/-! # Transporter naturality of the Harris CM map from relative cochains to global forms -/

noncomputable section

open _root_.CategoryTheory
open scoped ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section RelativeComplexMap

variable {Kg : Type} [Group Kg] {Lg : Type} [LieRing Lg] [LieAlgebra ℂ Lg]
  (P : HarishChandraPair Kg Lg) {M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]
  {ρM : Representation ℂ Kg M} {πM : Lg →ₗ⁅ℂ⁆ Module.End ℂ M}
  {ρN : Representation ℂ Kg N} {πN : Lg →ₗ⁅ℂ⁆ Module.End ℂ N}
  {X Y : CochainComplex (ModuleCat.{0} ℂ) ℕ}
  (s : ∀ q, P.cochains ρM πM q →ₗ[ℂ] X.X q)
  (t : ∀ q, P.cochains ρN πN q →ₗ[ℂ] Y.X q)
  (hs : ∀ q (c : P.cochains ρM πM q) (c' : P.cochains ρM πM (q + 1)),
    chevalleyEilenbergDifferential πM q c.1 = ⇑c'.1 → (X.d q (q + 1)).hom (s q c) = s (q + 1) c')
  (ht : ∀ q (c : P.cochains ρN πN q) (c' : P.cochains ρN πN (q + 1)),
    chevalleyEilenbergDifferential πN q c.1 = ⇑c'.1 → (Y.d q (q + 1)).hom (t q c) = t (q + 1) c')

private theorem relativeCohomologyToHomology_natural (φ : X ⟶ Y)
    (f : coefficientIntertwiners ρM πM ρN πN) (q : ℕ)
    (h : ∀ c : P.cochains ρM πM q, (φ.f q).hom (s q c) =
      t q ⟨f.1.compAlternatingMap c.1, P.compAlternatingMap_mem_cochains f q c.2⟩)
    (x : P.cohomology ρM πM q) :
    (HomologicalComplex.homologyMap φ q).hom (relativeCohomologyToHomology P X s hs q x) =
      relativeCohomologyToHomology P Y t ht q (P.cohomologyMap f q x) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let v : P.cocycles ρN πN q := ⟨f.1.compAlternatingMap u.1, P.compAlternatingMap_mem_cocycles f u.2⟩
  rw [relativeCohomologyToHomology_mk, P.cohomologyMap_mk f q u v.2, relativeCohomologyToHomology_mk]
  let uX := (X.liftCycles (relativeCocycleHom P X s q) (q + 1) (by simp)
    (relativeCocycleHom_d P X s hs q)).hom u
  let vY := (Y.liftCycles (relativeCocycleHom P Y t q) (q + 1) (by simp)
    (relativeCocycleHom_d P Y t ht q)).hom v
  have hu : (X.iCycles q).hom uX = s q ⟨u.1, u.2.1⟩ := by
    change (X.liftCycles (relativeCocycleHom P X s q) (q + 1) (by simp)
      (relativeCocycleHom_d P X s hs q) ≫ X.iCycles q).hom u = _
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have hv : (Y.iCycles q).hom vY = t q ⟨v.1, v.2.1⟩ := by
    change (Y.liftCycles (relativeCocycleHom P Y t q) (q + 1) (by simp)
      (relativeCocycleHom_d P Y t ht q) ≫ Y.iCycles q).hom v = _
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have hcycles : (HomologicalComplex.cyclesMap φ q).hom uX = vY := by
    apply (ModuleCat.mono_iff_injective (Y.iCycles q)).mp inferInstance
    change (HomologicalComplex.cyclesMap φ q ≫ Y.iCycles q).hom uX = (Y.iCycles q).hom vY
    rw [HomologicalComplex.cyclesMap_i, ModuleCat.hom_comp, LinearMap.comp_apply, hu, hv]
    exact h ⟨u.1, u.2.1⟩
  change (X.homologyπ q ≫ HomologicalComplex.homologyMap φ q).hom uX = (Y.homologyπ q).hom vY
  rw [HomologicalComplex.homologyπ_naturality]
  exact congrArg (Y.homologyπ q).hom hcycles

end RelativeComplexMap

namespace PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal NumberField _root_.Algebra
open Langlands.Analysis Langlands.Sheaf.Equivariant SmoothFormComplex SmoothFormDescent
open Langlands.Cohomology.TopologicalDerivedSections Langlands.Cohomology.CompactScalarExtensionMap
open scoped Classical

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  {U V : SmallCMLevel D} (b : V ⟶ U)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf(" S ")" => (inverseOpposite (S).obj).subgroup
local notation "σA" => D.automorphicCharacterFiniteAction C z χ
local notation "Forms(" S ")" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  σA (Kf(S))
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "ιQ" => D.actualUnitaryPairInclusion C
local notation "𝔤¹" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "ρQ(" S ")" => cmHarrisLevelUnitaryKAction D C χ (U := S)
local notation "πQ(" S ")" => cmHarrisLevelUnitaryLieAction D C χ (U := S)
local notation "ξK" => D.coefficientCharacterKAction C z χ⁻¹ (D.positiveRealScalarStabilizer_commute C) ρ
local notation "ξL" => D.coefficientCharacterLieAction C z χ⁻¹ (D.positiveRealScalarStabilizer_ad C) ρ
local notation "ρT(" S ")" => Representation.tprod (ρQ(S)) ((ξK).comp (ιQ).groupHom)
local notation "πT(" S ")" => lieTensorRepresentation (πQ(S)) ((ξL).comp (ιQ).lieHom)
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "elt" => ((cmHarrisInverseOppositeLevel D).map b).element
local notation "σb" => (cmHarrisComplexPointTower D C).map b

attribute [local instance] cmHarrisCochainFintypeEmb cmHarrisCochainCharacterFormsAddCommGroup
  cmHarrisCochainFormsAddCommGroup

local notation "τb" => fixedLevelTranslate (σG := σA) (U := Kf(U)) (U' := Kf(V))
  (D.automorphicCharacterKAction C z χ (D.positiveRealScalarStabilizer_commute C))
  (D.automorphicCharacterLieAction C z χ (D.positiveRealScalarStabilizer_ad C))
  (D.automorphicCharacterFiniteAction_commute_k C z χ (D.positiveRealScalarStabilizer_commute C))
  (D.automorphicCharacterFiniteAction_commute_lie C z χ (D.positiveRealScalarStabilizer_ad C))
  elt ((cmHarrisInverseOppositeLevel D).map b).respects

/-- Finite-adelic translation of the level-fixed forms, tensored with the identity on the
coefficient vectors of character `χ⁻¹`. -/
abbrev cmHarrisLevelTensorTranslate := tensorRightCoefficientIntertwiners (ξK) (ξL) (τb)

/-- Finite-adelic translation of the tensor of level-fixed forms and coefficients, as an
intertwiner for the norm-one pair. -/
abbrev cmHarrisLevelUnitaryTensorTranslate : coefficientIntertwiners (ρT(U)) (πT(U)) (ρT(V)) (πT(V)) :=
  restrictCoefficientIntertwiner (ιQ) (cmHarrisLevelTensorTranslate D C χ ρ b)

omit [IsScalarTower ℚ F A] in
private theorem cmHarrisFormEval_translate (h : G¹) (g : Gf) :
    (cmHarrisFormEval D C χ V ρ h g).comp (cmHarrisLevelUnitaryTensorTranslate D C χ ρ b).1 =
      cmHarrisFormEval D C χ U ρ h (g * elt) := by
  refine TensorProduct.ext' fun f w => ?_
  rw [LinearMap.comp_apply]
  change cmHarrisFormEval D C χ V ρ h g
    ((cmHarrisLevelTensorTranslate D C χ ρ b).1 (f ⊗ₜ w)) = _
  rw [cmHarrisLevelTensorTranslate, tensorRightCoefficientIntertwiners_apply_tmul,
    cmHarrisFormEval_tmul, cmHarrisFormEval_tmul, fixedLevelTranslate_apply_coe]
  congr 1
  exact D.finiteTranslation_apply_coe elt (D.automorphicToSmooth C f.1.1)
    (cmHarrisRealPoint D C (1 * j h), g)

variable (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
  0 < (AlgebraInvolution.multiplier
    (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)

/-- The transporter pullback on the complexes of global equivariant forms. -/
abbrev cmHarrisFormSectionsPullback :
    sectionsComplex (cmHarrisFormComplex D C U hpos ρF) ⟶
      sectionsComplex (cmHarrisFormComplex D C V hpos ρF) :=
  sectionsPushforwardMap ℂ σb (cmHarrisFormComplexPullback D C b hpos ρF)

omit [IsScalarTower ℚ F A] in
private theorem cmHarrisCochainSection_natural (q : ℕ) (c : (Q).cochains (ρT(U)) (πT(U)) q) :
    ((cmHarrisFormSectionsPullback D C ρ b hpos).f q).hom (cmHarrisCochainSection D C χ U ρ hpos q c) =
      cmHarrisCochainSection D C χ V ρ hpos q
        ⟨(cmHarrisLevelUnitaryTensorTranslate D C χ ρ b).1.compAlternatingMap c.1,
          (Q).compAlternatingMap_mem_cochains (cmHarrisLevelUnitaryTensorTranslate D C χ ρ b) q c.2⟩ := by
  have hp := sectionsPushforwardMap_f ℂ σb (cmHarrisFormComplexPullback D C b hpos ρF) q
  change (cmHarrisFormSectionsPullback D C ρ b hpos).f q = _ at hp
  rw [hp]
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  change cmHarrisCochainFormAt D C χ U ρ c.1 (x.1.2 * elt) x.1.1.1 w =
    cmHarrisCochainFormAt D C χ V ρ
      ((cmHarrisLevelUnitaryTensorTranslate D C χ ρ b).1.compAlternatingMap c.1) x.1.2 x.1.1.1 w
  rw [cmHarrisCochainFormAt_apply D C χ U ρ _ _ x.1.1.2,
    cmHarrisCochainFormAt_apply D C χ V ρ _ _ x.1.1.2, LinearMap.compAlternatingMap_apply,
    ← LinearMap.comp_apply, cmHarrisFormEval_translate D C χ ρ b]

/-- The comparison from relative cohomology to global form cohomology sends translation by a
transporter to pullback along its map of the Harris CM tower. -/
theorem cmHarrisCochainCohomologyMap_naturality (q : ℕ) (x : (Q).cohomology (ρT(U)) (πT(U)) q) :
    (HomologicalComplex.homologyMap (cmHarrisFormSectionsPullback D C ρ b hpos) q).hom
        (cmHarrisCochainCohomologyMap D C χ U ρ hpos q x) =
      cmHarrisCochainCohomologyMap D C χ V ρ hpos q
        ((Q).cohomologyMap (cmHarrisLevelUnitaryTensorTranslate D C χ ρ b) q x) :=
  relativeCohomologyToHomology_natural (Q)
    (X := sectionsComplex (cmHarrisFormComplex D C U hpos ρF))
    (Y := sectionsComplex (cmHarrisFormComplex D C V hpos ρF))
    (cmHarrisCochainSection D C χ U ρ hpos)
    (cmHarrisCochainSection D C χ V ρ hpos)
    (fun _ _ _ hd => cmHarrisCochainSection_d D C χ U ρ hpos hd)
    (fun _ _ _ hd => cmHarrisCochainSection_d D C χ V ρ hpos hd)
    (cmHarrisFormSectionsPullback D C ρ b hpos) (cmHarrisLevelUnitaryTensorTranslate D C χ ρ b) q
    (cmHarrisCochainSection_natural D C χ ρ b hpos q) x

end PEL.HarrisTaylorCMWeilLevel

end Langlands.Shimura
