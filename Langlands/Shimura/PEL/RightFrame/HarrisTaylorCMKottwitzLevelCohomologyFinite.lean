import Langlands.Shimura.PEL.HarrisCMAutomorphicSmoothLevelProof
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyFinite

/-! # Finiteness of relative cohomology on the automorphic level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem finite_tensorCohomology_of_sum_retractions
    {K 𝔩 A B T : Type*} [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [Fintype T]
    {V : T → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
    (pair : HarishChandraPair K 𝔩)
    {κ : Representation ℂ K A} {δ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ A}
    {κT : ∀ t, Representation ℂ K (V t)} {δT : ∀ t, 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ (V t)}
    (κB : Representation ℂ K B) (δB : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ B)
    (ι : ∀ t, coefficientIntertwiners (κT t) (δT t) κ δ)
    (p : ∀ t, coefficientIntertwiners κ δ (κT t) (δT t))
    (hp : ∑ t, (ι t).val.comp (p t).val = LinearMap.id)
    (q : ℕ) (hV : ∀ t, Module.Finite ℂ (pair.tensorCohomology (κT t) (δT t) κB δB q)) :
    Module.Finite ℂ (pair.tensorCohomology κ δ κB δB q) := by
  let inc := fun t => tensorRightCoefficientIntertwiners κB δB (ι t)
  let pr := fun t => tensorRightCoefficientIntertwiners κB δB (p t)
  let left := fun t => pair.cohomologyMap (inc t) q
  let right := fun t => pair.cohomologyMap (pr t) q
  have hsum : ∑ t, coefficientIntertwinersComp (pr t) (inc t) = coefficientIntertwinersId _ _ := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro a b
    simp only [Submodule.coe_sum, LinearMap.sum_apply, coefficientIntertwinersComp,
      LinearMap.comp_apply, inc, pr, tensorRightCoefficientIntertwiners_apply_tmul,
      coefficientIntertwinersId, LinearMap.id_apply, ← TensorProduct.sum_tmul]
    have ha := LinearMap.congr_fun hp a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at ha
    exact congrArg (fun x : A => x ⊗ₜ[ℂ] b) ha
  have hcoh : ∑ t, (left t).comp (right t) = LinearMap.id := by
    calc
      ∑ t, (left t).comp (right t) =
          ∑ t, pair.cohomologyMap (coefficientIntertwinersComp (pr t) (inc t)) q :=
        Finset.sum_congr rfl fun t _ => (pair.cohomologyMap_comp (pr t) (inc t) q).symm
      _ = pair.cohomologyMap (∑ t, coefficientIntertwinersComp (pr t) (inc t)) q :=
        (map_sum (pair.cohomologyMapLinear q) _ _).symm
      _ = LinearMap.id := by rw [hsum, pair.cohomologyMap_id]
  let : ∀ t, Module.Finite ℂ (pair.tensorCohomology (κT t) (δT t) κB δB q) := hV
  let F : (∀ t, pair.tensorCohomology (κT t) (δT t) κB δB q) →ₗ[ℂ]
      pair.tensorCohomology κ δ κB δB q :=
    ∑ t, (left t).comp (LinearMap.proj t)
  exact Module.Finite.of_surjective F fun c => ⟨fun t => right t c, by
    simpa only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.id_apply]
      using LinearMap.congr_fun hcoh c⟩

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : positiveRealScalars →* ℂˣ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "J" => (inverseOpposite U.obj).subgroup
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "n" => r + 1
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "κχ" => D.coefficientCharacterKAction C z χ⁻¹ hz ρ
local notation "δχ" => D.coefficientCharacterLieAction C z χ⁻¹ had ρ
local notation "κa" => D.automorphicCharacterLevelKAction C z χ hz J
local notation "δa" => D.automorphicCharacterLevelLieAction C z χ had J
local notation "ρc" => cmHarrisUnitaryCoefficientRep D C ρ
local notation "δc" => cmHarrisUnitaryCoefficientLie D C ρ
local notation "κc" => (ρc).comp (Kc).subtype
local notation "inclW" => cmHarrisCharacterCoefficientInclusion D C χ ρ
local notation "Auto" => D.automorphicCharacterForms C z χ
local notation "AutoLevel" => Langlands.fixedVectors (R := ℂ) (V := Auto)
  (D.automorphicCharacterFiniteAction C z χ) J

private local instance : AddCommGroup AutoLevel := @Submodule.addCommGroup ℂ Auto _ _ _ (AutoLevel)
private local instance : Module ℂ AutoLevel := @Submodule.module ℂ Auto _ _ _ (AutoLevel)

set_option maxHeartbeats 1300000 in
/-- The automorphic relative cohomology of a fixed character at a small level is
finite-dimensional for division data. -/
theorem finite_cmHarrisAutomorphicCharacterLevelCohomology (hD : D.IsDivision) (q : ℕ) :
    Module.Finite ℂ ((D.archimedeanPair C).tensorCohomology κa δa κχ δχ q) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hD
  let : Fintype S.index := @Fintype.ofFinite _ S.finite_index
  let Γ := cmHarrisComponentLatticeFamily D C S
  let iΓ := harrisUnitaryFamilySingle Γ
  let pΓ := harrisUnitaryFamilyProj Γ
  let : Module.Finite ℂ ((Q).tensorCohomology (harrisUnitaryFamilyCompactAction Γ)
      (harrisUnitaryFamilyDifferential Γ) κc δc q) := by
    refine finite_tensorCohomology_of_sum_retractions (Q) κc δc iΓ pΓ ?_ q ?_
    · apply LinearMap.ext
      intro f
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
      change (∑ i : S.index, Pi.single i (f i)) = f
      exact Finset.univ_sum_single f
    · intro i
      let := S.discrete i
      let := S.compact i
      exact harrisUnitarySmoothCohomologyFinite (n) I d D.rank_gt_one (Γ i) (S.discrete i)
        (S.compact i) (harrisUnitarySmoothLieAction (Γ i))
        isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction
        (ℂ ⊗[K] W) ρc δc (isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ) q
  obtain ⟨p, hp⟩ := exists_cmHarrisCharacterCoefficientRetraction D C χ ρ
  have hi := cmHarrisComponentRestriction_cohomologyMap_injective D C χ S inclW p hp q
  let e := D.actualUnitaryRelativeCohomologyEquiv C (Nat.succ_pos r)
    (Representation.tprod κa κχ) (lieTensorRepresentation δa δχ)
    (D.automorphicLevelTensor_positiveRealScalar C ρ χ J)
    (D.automorphicLevelTensor_positiveRealScalarLie C ρ χ J) q
  let g := (Q).cohomologyMap
    (tensorMapCoefficientIntertwiners (cmHarrisComponentRestrictionIntertwiner D C χ S) inclW) q
  exact Module.Finite.of_injective (g.comp e.toLinearMap) (hi.comp e.injective)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
