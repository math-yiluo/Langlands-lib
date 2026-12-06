import Langlands.Representation.Archimedean.IsotypicMultiplicityFiniteVectors
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct

/-! # The matrix multiplicity action and its Lie algebra action -/

noncomputable section

open Langlands.Archimedean
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Shimura.KottwitzReal

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "K" => harrisUnitaryCompact n I d
local notation "K₁" => harrisUnitaryCompact n Unit ()
local notation "J" => harrisMatrixCompactComplement n d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "L₁" => HarrisUnitaryLieAlgebra n Unit
local notation "P" => harrisUnitaryStabilizerPair n I d
local notation "P₁" => harrisUnitaryStabilizerPair n Unit ()
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "incL" => (harrisFactorLieInclusion n d : L₁ →ₗ⁅ℂ⁆ L)

private theorem complement_coord (g : U) (hg : g ∈ J) : g.val.val d = 1 :=
  congrArg (fun a : U₁ => a.val.val ()) (MonoidHom.mem_ker.mp hg)

/-- Inclusion of the distinguished factor's testing compact subgroup. -/
def harrisMatrixCompactFactorInclusion : K₁ →* K :=
  ((inc).comp (K₁).subtype).codRestrict K fun a =>
    harrisMatrixFactorInclusion_mem n d a.val a.property

theorem continuous_harrisMatrixCompactFactorInclusion :
    Continuous (harrisMatrixCompactFactorInclusion n d) :=
  ((continuous_harrisMatrixFactorInclusion n d).comp continuous_subtype_val).subtype_mk _

private theorem complement_ad (k : J) (Y : L₁) :
    (P).ad ⟨k.val, harrisMatrixCompactComplement_le n d k.property⟩ (incL Y) =
      incL Y := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  change k.val.val.val i * (incL Y).matrices i * (k⁻¹).val.val.val i =
    (incL Y).matrices i
  rw [harrisFactorLieInclusion_matrices]
  by_cases hi : i = d
  · subst i
    rw [complement_coord n d k.val k.property, complement_coord n d _ (k⁻¹).property,
      one_mul, mul_one]
  · rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]

private theorem inclusion_ad (k : K₁) (Y : L₁) :
    (P).ad (harrisMatrixCompactFactorInclusion n d k) (incL Y) = incL ((P₁).ad k Y) := by
  let k' := harrisUnitaryCompactComparison n Unit () k
  have h := harrisFactorLieInclusion_ad n d k' Y
  change harrisFactorLieInclusion n d (harrisUnitaryAd n Unit () k'.val Y) =
    harrisUnitaryAd n I d (harrisFactorKInclusion n d k').val (incL Y) at h
  change HarrisUnitaryGroup.adjoint n I d (inc k.val) (incL Y) =
    incL (HarrisUnitaryGroup.adjoint n Unit () k.val Y)
  rw [harrisUnitaryStabilizer_adjoint_eq, harrisUnitaryStabilizer_adjoint_eq]
  exact h.symm

private theorem inclusion_tangent (γ : ℝ → K₁) (Y : L₁) (hγ : (P₁).IsTangent γ Y) :
    (P).IsTangent (fun t => harrisMatrixCompactFactorInclusion n d (γ t)) (incL Y) := by
  change IsHarrisUnitaryTangent (fun t => (γ t).val) Y at hγ
  change IsHarrisUnitaryTangent (fun t => inc (γ t).val) (incL Y)
  refine ⟨(congrArg (inc) hγ.1).trans (map_one (inc)), fun i a b => ?_⟩
  by_cases hi : i = d
  · subst i
    simpa only [harrisFactorInclusion_val, Pi.mulSingle_eq_same,
      harrisFactorLieInclusion_matrices, Pi.single_eq_same] using hγ.2 () a b
  · simpa only [harrisFactorInclusion_val, Pi.mulSingle_eq_of_ne hi,
      harrisFactorLieInclusion_matrices, Pi.single_eq_of_ne hi, Matrix.zero_apply] using
        (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℂ) a b))

private theorem inclusion_realForm {Y : L₁} (hY : Y ∈ harrisUnitaryRealForm n Unit ()) :
    incL Y ∈ harrisUnitaryRealForm n I d := by
  change Y.matrices + harrisArchimedeanInvolution n Unit () Y.matrices = 0 at hY
  change (incL Y).matrices + harrisArchimedeanInvolution n I d (incL Y).matrices = 0
  funext i
  change (incL Y).matrices i +
    signatureAdjoint n (if i = d then n - 1 else n) ((incL Y).matrices i) = 0
  by_cases hi : i = d
  · subst i
    have h := congrFun hY ()
    change Y.matrices () + signatureAdjoint n (if () = () then n - 1 else n)
      (Y.matrices ()) = 0 at h
    simpa [harrisFactorLieInclusion_matrices] using h
  · rw [harrisFactorLieInclusion_matrices, Pi.single_eq_of_ne hi]
    simp [signatureAdjoint]

private theorem inclusion_exp (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n Unit ()) (t : ℝ) :
    inc (harrisUnitaryExpCurve Y hY t) =
      harrisUnitaryExpCurve (incL Y) (inclusion_realForm n d hY) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change (Pi.mulSingle d (NormedSpace.exp (t • Y.matrices ())) :
    I → Matrix (Fin n) (Fin n) ℂ) i = NormedSpace.exp (t • (incL Y).matrices i)
  rw [harrisFactorLieInclusion_matrices]
  by_cases hi : i = d
  · subst i
    rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hi, Pi.single_eq_of_ne hi, smul_zero, NormedSpace.exp_zero]

variable (R : HarrisMatrixRealRepresentation n I d) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)

local notation "actionR" => R.action
local notation "M" => multiplicitySpace actionR J τ
local notation "α" => multiplicityAction actionR J τ inc (harrisMatrixCompactComplement_commute n d)
local notation "κ" => harrisMatrixCompactAction n I d actionR
local notation "κ₁" => harrisMatrixCompactAction n Unit () α
local notation "Vfin" => (FiniteVectors.subrepresentation κ).toSubmodule
local notation "Mfin" => (FiniteVectors.subrepresentation κ₁).toSubmodule
local notation "ρ" => FiniteVectors.representation κ
local notation "ρ₁" => FiniteVectors.representation κ₁
local notation "coord" => finiteCoord (π := actionR) (τ := τ)
  (hcomm := harrisMatrixCompactComplement_commute n d) (harrisMatrixUnitaryProduct_factors n d)

private local instance : Module ℂ Mfin := Submodule.module (Mfin)

local instance : MulAction ℂ Mfin := (Submodule.module (Mfin)).toMulAction

local instance : ContinuousSMul ℝ ↥M := by
  let _ : NormedSpace ℝ ↥M := Submodule.normedSpace (M)
  exact IsBoundedSMul.continuousSMul

private theorem lie_commutes (k : J) (Y : L₁) (v w : Vfin)
    (hw : (w : R.Space) = actionR k.val v) :
    (R.lie (incL Y) w : R.Space) = actionR k.val (R.lie (incL Y) v : R.Space) := by
  let a : K := ⟨k.val, harrisMatrixCompactComplement_le n d k.property⟩
  have hw' : w = ρ a v := Subtype.ext hw
  have h := R.isGKModule.2.2.2 a (incL Y) v
  rw [complement_ad n d k Y, ← hw'] at h
  exact congrArg Subtype.val h.symm

/-- The distinguished Lie algebra acts coordinatewise on the compact-finite multiplicity vectors. -/
def harrisMatrixMultiplicityLie : L₁ →ₗ⁅ℂ⁆ Module.End ℂ Mfin :=
  multiplicityLieAction (harrisMatrixUnitaryProduct_factors n d)
    (harrisMatrixFactorInclusion_mem n d) (R.lie.comp incL) (lie_commutes n d R)

local notation "μlie" => harrisMatrixMultiplicityLie n d R τ

/-- The multiplicity Lie action satisfies the Harish-Chandra pair axioms
and differentiates the group action along real-form exponentials. -/
def HarrisMatrixMultiplicityLieStatement : Prop :=
  (P₁).IsGKModule ρ₁ μlie ∧
    ∀ (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n Unit ()) (x : Mfin),
      HasDerivAt (fun t : ℝ => α (harrisUnitaryExpCurve Y hY t)
        (x : M)) (μlie Y x : M) 0

theorem harrisMatrixMultiplicityLie_statement : HarrisMatrixMultiplicityLieStatement n d R τ := by
  constructor
  · let F : Mfin →ₗ[ℂ] Fin m → Vfin := LinearMap.pi coord
    have hinj : Function.Injective F := by
      intro x y hxy
      apply ext_finiteCoord (harrisMatrixUnitaryProduct_factors n d)
      intro i
      exact congrArg (fun f : Fin m → Vfin => f i) hxy
    obtain ⟨Q, hQ⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    let ell (ℓ : Mfin →ₗ[ℂ] ℂ) (i : Fin m) :=
      (ℓ.comp Q).comp (LinearMap.single ℂ (fun _ : Fin m => Vfin) i)
    have split (ℓ : Mfin →ₗ[ℂ] ℂ) (x : Mfin) :
        ℓ x = ∑ i, ell ℓ i (coord i x) := by
      change ℓ x = ∑ i, ℓ (Q (Pi.single i (F x i)))
      rw [← map_sum, ← map_sum, Finset.univ_sum_single]
      exact congrArg ℓ (LinearMap.congr_fun hQ x).symm
    have compact_coord (a : K₁) (x : Mfin) (i : Fin m) :
        coord i (ρ₁ a x) = ρ (harrisMatrixCompactFactorInclusion n d a) (coord i x) := rfl
    refine ⟨isFiniteVector_continuousFinite, ?_, ?_, ?_⟩
    · intro x ℓ
      simp_rw [split ℓ (ρ₁ _ x), compact_coord]
      exact continuous_finsetSum _ fun i _ =>
        (R.isGKModule.2.1 (coord i x) (ell ℓ i)).comp
          (continuous_harrisMatrixCompactFactorInclusion n d)
    · intro γ Y hγ x ℓ
      simp_rw [split ℓ (ρ₁ _ x), compact_coord, split ℓ (μlie Y x)]
      exact HasDerivAt.fun_sum fun i _ =>
        R.isGKModule.2.2.1 _ _ (inclusion_tangent n d γ Y hγ) (coord i x) (ell ℓ i)
    · intro a Y x
      apply ext_finiteCoord (harrisMatrixUnitaryProduct_factors n d)
      intro i
      rw [compact_coord]
      change ρ (harrisMatrixCompactFactorInclusion n d a) (R.lie (incL Y) (coord i x)) =
        R.lie (incL ((P₁).ad a Y)) (coord i (ρ₁ a x))
      rw [compact_coord, ← inclusion_ad n d a Y]
      exact R.isGKModule.2.2.2 _ _ _
  · intro Y hY x
    apply hasDerivAt_multiplicityAction (harrisMatrixUnitaryProduct_factors n d)
      (harrisMatrixFactorInclusion_mem n d) (R.lie.comp incL) (lie_commutes n d R)
    intro v
    change HasDerivAt (fun t : ℝ => actionR (inc (harrisUnitaryExpCurve Y hY t)) (v : R.Space))
      (R.lie (incL Y) v : R.Space) 0
    simpa only [inclusion_exp n d Y hY] using
      R.differentiates (incL Y) (inclusion_realForm n d hY) v

end Langlands.Shimura.KottwitzReal
