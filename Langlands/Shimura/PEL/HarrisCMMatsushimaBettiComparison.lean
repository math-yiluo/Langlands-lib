import Langlands.Shimura.PEL.HarrisTaylorCMCochainFormsNaturality
import Langlands.Shimura.PEL.HarrisTaylorCMCochainFormsInjectivity
import Langlands.Shimura.PEL.HarrisCMMatsushimaAutomorphicReduction
import Langlands.Shimura.Unitary.SimilitudeCentralTensorTriviality

/-! # The transporter-natural Matsushima injection into complex Betti cohomology -/

noncomputable section

open _root_.CategoryTheory Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal NumberField _root_.Algebra
open Langlands.Archimedean HarishChandraPair Langlands.Analysis
open Langlands.Shimura.SmallLevelGaloisTower Langlands.Shimura.RestrictedLevelColimit
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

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
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : positiveRealScalars →* ℂˣ)

local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "σA" => D.automorphicCharacterFiniteAction C z χ
local notation "ρA" => D.automorphicCharacterKAction C z χ hz
local notation "πA" => D.automorphicCharacterLieAction C z χ had
local notation "hK" => D.automorphicCharacterFiniteAction_commute_k C z χ hz
local notation "hL" => D.automorphicCharacterFiniteAction_commute_lie C z χ had
local notation "ρW" => D.coefficientCharacterKAction C z χ⁻¹ hz ρ
local notation "πW" => D.coefficientCharacterLieAction C z χ⁻¹ had ρ
local notation "Kf(" S ")" => (inverseOpposite (S).obj).subgroup
local notation "P" => D.archimedeanPair C
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) (E →+* ℝ) C.distinguished
local notation "ιQ" => D.actualUnitaryPairInclusion C
local notation "ρT(" S ")" => (D.automorphicCharacterLevelKAction C z χ hz (Kf(S))).tprod (ρW)
local notation "πT(" S ")" => lieTensorRepresentation
  (D.automorphicCharacterLevelLieAction C z χ had (Kf(S))) (πW)
local notation "Rel(" S "," q ")" => D.automorphicCharacterLevelCohomology C z χ hz had (Kf(S)) ρ q

attribute [local instance] cmHarrisCochainFintypeEmb cmHarrisCochainCharacterFormsAddCommGroup
  cmHarrisCochainFormsAddCommGroup

private abbrev normOneRestriction (U : SmallCMLevel D) (q : ℕ) :
    Rel(U, q) ≃ₗ[ℂ] (Q).cohomology ((ρT(U)).comp (ιQ).groupHom) ((πT(U)).comp (ιQ).lieHom) q :=
  D.actualUnitaryRelativeCohomologyEquiv C (Nat.succ_pos r) (ρT(U)) (πT(U))
    (D.automorphicLevelTensor_positiveRealScalar C ρ χ (Kf(U)))
    (D.automorphicLevelTensor_positiveRealScalarLie C ρ χ (Kf(U))) q

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem normOneRestriction_natural {U V : SmallCMLevel D} (b : V ⟶ U) (q : ℕ)
    (x : Rel(U, q)) :
    normOneRestriction D C ρ χ V q ((P).cohomologyMap (cmHarrisLevelTensorTranslate D C χ ρ b) q x) =
      (Q).cohomologyMap (cmHarrisLevelUnitaryTensorTranslate D C χ ρ b) q
        (normOneRestriction D C ρ χ U q x) :=
  LinearMap.congr_fun (cohomologyPullback_natural (ιQ) (cmHarrisLevelTensorTranslate D C χ ρ b) q) x

variable (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
  0 < (AlgebraInvolution.multiplier
    (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)
  (hdiv : D.IsDivision)

/-- The levelwise Matsushima map into complexified Betti cohomology of the Harris CM quotient. -/
def cmHarrisRelativeBettiMap (U : SmallCMLevel D) (q : ℕ) :
    Rel(U, q) →ₗ[ℂ] ℂ ⊗[K] cmHarrisBettiCohomology D C ρ U q :=
  (cmHarrisComplexBettiDeRhamEquiv D C U ρ hpos hdiv q).symm.toLinearMap ∘ₗ
    cmHarrisCochainCohomologyMap D C χ U ρ hpos q ∘ₗ (normOneRestriction D C ρ χ U q).toLinearMap

omit [IsScalarTower ℚ F A] in
private theorem cmHarrisRelativeBettiMap_injective (U : SmallCMLevel D) (q : ℕ) :
    Function.Injective (cmHarrisRelativeBettiMap D C ρ χ hpos hdiv U q) :=
  (cmHarrisComplexBettiDeRhamEquiv D C U ρ hpos hdiv q).symm.injective.comp
    ((cmHarrisCochainCohomologyMap_injective D C χ U ρ hpos hdiv q).comp
      (normOneRestriction D C ρ χ U q).injective)

private theorem cmHarrisRelativeBettiMap_natural {U V : SmallCMLevel D} (b : V ⟶ U) (q : ℕ)
    (x : Rel(U, q)) :
    LinearMap.baseChange ℂ (cmHarrisBettiPullback D C ρ b q).hom
        (cmHarrisRelativeBettiMap D C ρ χ hpos hdiv U q x) =
      cmHarrisRelativeBettiMap D C ρ χ hpos hdiv V q
        ((P).cohomologyMap (cmHarrisLevelTensorTranslate D C χ ρ b) q x) := by
  let eU := cmHarrisComplexBettiDeRhamEquiv D C U ρ hpos hdiv q
  let eV := cmHarrisComplexBettiDeRhamEquiv D C V ρ hpos hdiv q
  apply eV.injective
  have h := LinearMap.congr_fun (cmHarrisComplexBettiDeRhamEquiv_naturality D C b hpos ρ hdiv q)
    (cmHarrisRelativeBettiMap D C ρ χ hpos hdiv U q x)
  let pull := (HomologicalComplex.homologyMap (cmHarrisFormSectionsPullback D C ρ b hpos) q).hom
  let fU := cmHarrisCochainCohomologyMap D C χ U ρ hpos q
  let fV := cmHarrisCochainCohomologyMap D C χ V ρ hpos q
  let xU := normOneRestriction D C ρ χ U q x
  let xV := normOneRestriction D C ρ χ V q
    ((P).cohomologyMap (cmHarrisLevelTensorTranslate D C χ ρ b) q x)
  refine h.trans ?_
  change pull (eU (eU.symm (fU xU))) = eV (eV.symm (fV xV))
  calc
    _ = pull (fU xU) := congrArg pull (eU.apply_symm_apply (fU xU))
    _ = fV ((Q).cohomologyMap (cmHarrisLevelUnitaryTensorTranslate D C χ ρ b) q xU) :=
      cmHarrisCochainCohomologyMap_naturality D C χ ρ b hpos q xU
    _ = fV xV := congrArg fV (normOneRestriction_natural D C ρ χ b q x).symm
    _ = _ := (eV.apply_symm_apply (fV xV)).symm

variable (J : Type) (q : ℕ)

private def bettiDiagonal (U : SmallCMLevel D) :
    cmHarrisBettiCohomology D C ρ U q →ₗ[K] (J → cmHarrisBettiCohomology D C ρ U q) :=
  LinearMap.pi fun _ => LinearMap.id

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem bettiDiagonal_baseChange_injective [Nonempty J] (U : SmallCMLevel D) :
    Function.Injective ((bettiDiagonal D C ρ J q U).baseChange ℂ) := by
  obtain ⟨i⟩ := ‹Nonempty J›
  let p : (J → cmHarrisBettiCohomology D C ρ U q) →ₗ[K] cmHarrisBettiCohomology D C ρ U q :=
    LinearMap.proj i
  have he : p.comp (bettiDiagonal D C ρ J q U) = LinearMap.id := rfl
  have h : Function.LeftInverse (p.baseChange ℂ)
      ((bettiDiagonal D C ρ J q U).baseChange ℂ) := by
    intro x
    have hbase := congrArg (fun f => f.baseChange ℂ) he
    simp only [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hbase
    exact LinearMap.congr_fun hbase x
  exact h.injective

/-- The injective Matsushima comparison to the complexified Betti product, compatible with
all small-level transporters. -/
def cmHarrisBettiNaturalRelativeComparison [Nonempty J] :
    NaturalRelativeComparison (cmHarrisComplexBettiLevelCohomology D C ρ J q) (σG := σA)
      (ρA) (πA) (hK) (hL) (P) (ρW) (πW) q where
  map U := (bettiDiagonal D C ρ J q U).baseChange ℂ ∘ₗ cmHarrisRelativeBettiMap D C ρ χ hpos hdiv U q
  naturality {V U} b x := by
    change ((cmHarrisBettiComponentLevelCohomology D C ρ J q).map b.op).hom.baseChange ℂ
        ((bettiDiagonal D C ρ J q U).baseChange ℂ (cmHarrisRelativeBettiMap D C ρ χ hpos hdiv U q x)) =
      (bettiDiagonal D C ρ J q V).baseChange ℂ
        (cmHarrisRelativeBettiMap D C ρ χ hpos hdiv V q
          ((P).cohomologyMap (cmHarrisLevelTensorTranslate D C χ ρ b) q x))
    have he : ((cmHarrisBettiComponentLevelCohomology D C ρ J q).map b.op).hom.comp
          (bettiDiagonal D C ρ J q U) =
        (bettiDiagonal D C ρ J q V).comp (cmHarrisBettiPullback D C ρ b q).hom := rfl
    have hbase := congrArg (fun f => f.baseChange ℂ) he
    simp only [LinearMap.baseChange_comp] at hbase
    exact (LinearMap.congr_fun hbase (cmHarrisRelativeBettiMap D C ρ χ hpos hdiv U q x)).trans
      (congrArg ((bettiDiagonal D C ρ J q V).baseChange ℂ)
        (cmHarrisRelativeBettiMap_natural D C ρ χ hpos hdiv b q x))
  injective U := (bettiDiagonal_baseChange_injective D C ρ J q U).comp
    (cmHarrisRelativeBettiMap_injective D C ρ χ hpos hdiv U q)

include hpos hdiv in
/-- Under the fixed-vector comparison, the levelwise Matsushima map gives a Hecke-linear
injection into the level-fixed vectors of the complexified Betti tower. -/
theorem exists_injective_cmHarrisAutomorphicBettiComparisonHom [Nonempty J] (U : SmallCMLevel D)
    (hfix : TowerFixedVectorComparison (cmHarrisBettiComponentLevelCohomology D C ρ J q ⋙
      trivialModuleAction K)) :
    ∃ f : cmHarrisAutomorphicBettiComparisonHom D C ρ z hz had U J q χ, Function.Injective f := by
  let B := cmHarrisBettiComponentLevelCohomology D C ρ J q
  have hfixC : TowerFixedVectorComparison (cmHarrisComplexBettiLevelCohomology D C ρ J q) := by
    intro V
    change FixedVectorComparison (B ⋙ extensionUsingAlgebra (inferInstance : Algebra K ℂ)) V
    rw [extensionUsingAlgebra_eq]
    exact (fixedVectorComparison_scalarExtension_iff (L := ℂ) B
      (isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ J q) V).mpr (hfix V)
  exact (cmHarrisBettiNaturalRelativeComparison D C ρ χ hpos hdiv J q).exists_heckeLinear_injective
    (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ J q) hfixC U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
