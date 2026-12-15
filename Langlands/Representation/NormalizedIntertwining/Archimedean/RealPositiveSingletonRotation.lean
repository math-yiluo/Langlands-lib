import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoDiscreteRealization
import Langlands.Representation.Archimedean.HarishChandraPairOneParameter

/-! # Rotation paths in the compact Levi of a real singleton -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open VoganThetaParabolic JacquetTranslation RealBlockRotation
open GLTwoLowestVector GLTwoLowestExpansion GLTwoPrincipalKFinite
open scoped TensorProduct Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
open private fixes generators swap0 swap1 from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonHead
open private glReal_mem_lieAlgebra from Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
open private plusCoefficient minusCoefficient from Langlands.Representation.RealReductive.Vogan.BlockRealParabolicCoordinates

local notation "R" => glReal 2
local notation "K" => RealReductiveGroup.maximalCompact (glReal 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "e" => mergedComplexLeviGrade 1
local notation "A" => glRealPairedLieMatrix σ hσ
local notation "D" => (!![1,0;0,-1] : M)
local notation "H" => LieEquiv.symm (A) D
local notation "ad" => RealReductiveGroup.pairAdjoint (glReal 2)

/-- The complexified real Lie element of a real matrix. -/
def realGenerator (Y : N) : (R).lieAlgebra := ⟨Y,glReal_mem_lieAlgebra Y⟩
local notation "J" => realGenerator (rotationGenerator 2 0)

theorem rotation_coord : (1 : ℂ) ⊗ₜ[ℝ] J = Complex.I • H := by
  apply (show Function.Injective (A) from (A).injective)
  rw [glRealPairedLieMatrix_tmul,map_smul,LieEquiv.apply_symm_apply,one_smul]
  let B := blockPairedBasisUnit σ hσ
  have hb : ((J : N).map Complex.ofReal) * (B : M) = (B : M) * (Complex.I • D) := by
    rw [show (B : M) = blockPairedBasis σ from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockPairedBasis,plusCoefficient,minusCoefficient,realGenerator,rotationGenerator,
        Equiv.Perm.permMatrix,swap0,swap1,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [mul_assoc,hb,← mul_assoc,Units.inv_mul,one_mul]

def rot (θ : ℝ) : K := ⟨blockRotation 2 0 θ,
  (glReal_mem_maximalCompact_iff 2 _).mpr (blockRotation_mem_unitaryCompact 2 0 θ)⟩

private theorem fixes_iff (k : K) : ad k H = H ↔
    (k.val : N) * rotationGenerator 2 0 = rotationGenerator 2 0 * (k.val : N) := by
  rw [← smul_right_inj Complex.I_ne_zero,← map_smul,← rotation_coord,
    VoganThetaParabolic.pairAdjoint_eq_complexAdjoint,(R).complexAdjoint_tmul]
  have inj : Function.Injective (fun Y : (R).lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y) := by
    intro Y Z h
    have h' := congrArg (TensorProduct.lift ((Complex.reLm).smulRight (LinearMap.id :
      (R).lieAlgebra →ₗ[ℝ] (R).lieAlgebra))) h
    simpa using h'
  rw [show (1 : ℂ) ⊗ₜ[ℝ] (R).adjoint k.val J = (1 : ℂ) ⊗ₜ[ℝ] J ↔ (R).adjoint k.val J = J from inj.eq_iff,
    ← Subtype.val_inj,(R).coe_adjoint_apply,glReal.toUnits_apply]
  change (k.val : N) * rotationGenerator 2 0 * (↑(k.val⁻¹) : N) = rotationGenerator 2 0 ↔ _
  constructor
  · intro h
    have t := congrArg (fun C : N => C * (k.val : N)) h
    simpa only [mul_assoc,Units.inv_mul,mul_one] using t
  · intro h; rw [h,mul_assoc,Units.mul_inv,mul_one]

private theorem rot_fixes (θ : ℝ) : ad (rot θ) H = H := by
  rw [fixes_iff]
  change (blockRotation 2 0 θ : N) * _ = _ * (blockRotation 2 0 θ : N)
  rw [rot_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationGenerator,Matrix.mul_apply,Fin.sum_univ_two]

private theorem is_rotation (k : K) (h : ad k H = H) : ∃ θ, k = rot θ := by
  obtain ⟨θ,hθ|hθ⟩ := unitaryCompact_two_cases ((glReal_mem_maximalCompact_iff 2 _).mp k.prop)
  · exact ⟨θ,Subtype.ext hθ⟩
  let t : K := ⟨epsUnit,(glReal_mem_maximalCompact_iff 2 _).mpr GLTwoDiscreteRealization.epsUnit_mem⟩
  have ht : ad t H = H := by
    have hkt : k = rot θ * t := Subtype.ext hθ
    rw [hkt,map_mul,Module.End.mul_apply] at h
    have h' := congrArg (ad (rot θ)⁻¹) (h.trans (rot_fixes θ).symm)
    simpa only [← Module.End.mul_apply,← map_mul,inv_mul_cancel_left,inv_mul_cancel,map_one,Module.End.one_apply] using h'
  have h' := congrArg (fun C : N => C 0 1) ((fixes_iff t).mp ht)
  norm_num [t,coe_epsUnit,rotationGenerator,Matrix.mul_apply,Fin.sum_univ_two] at h'

variable (Q : VoganThetaParabolic R)
  (hq : ∀ Y, Y ∈ Q.lie ↔ (A Y).BlockTriangular (OrderDual.toDual ∘ e))

include hq in
theorem rotation_paths : Q.parabolicPair.HasTangentOneParameterSubgroups := by
  intro k
  obtain ⟨θ,hθ⟩ := is_rotation (Q.levi.compactInclusion k) ((fixes Q hq _).mp k.val.prop)
  let γ (t : ℝ) : Q.levi.group.maximalCompact :=
    ⟨⟨(rot (t*θ)).val,(fixes Q hq _).mpr (rot_fixes _)⟩,
      (Q.levi.mem_maximalCompact _).mpr (rot (t*θ)).prop⟩
  have h0 : γ 0 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change blockRotation 2 0 (0*θ) = 1
    rw [zero_mul,blockRotation_zero]
  have hx : (1 : ℂ) ⊗ₜ[ℝ] (θ • J) ∈ Q.lie := by
    rw [TensorProduct.tmul_smul,rotation_coord,← Complex.coe_smul]
    exact Q.lie.smul_mem _ (Q.lie.smul_mem _ (generators Q hq).1)
  refine ⟨γ,⟨_,hx⟩,?_,h0,?_,?_⟩
  · refine ⟨?_,θ • J,rfl,?_⟩
    · change Q.levi.compactInclusion (γ 0) = 1
      rw [h0,map_one]
    · change HasDerivAt (fun t : ℝ => (blockRotation 2 0 (t * θ) : N))
        (θ • rotationGenerator 2 0) 0
      have hlt : 0 + 1 < 2 := by decide
      simp only [blockRotation_val_eq hlt]
      have h := hasDerivAt_rotMatrix hlt (0 * θ)
      have hm : rotMatrix hlt (0 * θ) = 1 := by simp [rotMatrix]
      rw [hm,mul_one] at h
      simpa only [one_mul,Function.comp_def,id_eq] using
        h.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const θ)
  · intro s t
    apply Subtype.ext; apply Subtype.ext
    change blockRotation 2 0 ((s + t) * θ) = blockRotation 2 0 (s*θ) * blockRotation 2 0 (t*θ)
    rw [add_mul,blockRotation_add]
  · apply Subtype.ext; apply Subtype.ext
    change (rot (1 * θ)).val = (Q.levi.compactInclusion k).val
    rw [one_mul,hθ]

/-- Lie equivariance suffices for the functional on the positive singleton. -/
def LieFunctionalReduction (Q : VoganThetaParabolic R) (W : ModuleRep.{0,0,0} Q.parabolicPair)
    (δ : Block ℝ 2) : Prop :=
  (∀ Y, Y ∈ Q.lie ↔ (A Y).BlockTriangular (OrderDual.toDual ∘ e)) →
  ∀ p : (descending 0 δ).Space →ₗ[ℂ] W.Space, p ≠ 0 →
    (∀ Y : Q.lie, ∀ x, p ((descending 0 δ).lieAction Y.val x) = W.lieAction Y (p x)) →
    Functional Q W δ

theorem lieFunctionalReduction (W : ModuleRep.{0,0,0} Q.parabolicPair) (δ : Block ℝ 2) :
    LieFunctionalReduction Q W δ := by
  intro h p hn hl
  let X := (descending 0 δ).restrictAlong (Q.zuckermanMap.comp Q.coinductionMap)
    (Q.zuckermanMap_isGeometric.comp Q.coinductionMap_isGeometric)
  exact ⟨p,hn,intertwines_group_of_lie (rotation_paths Q h) X.isGKModule W.isGKModule p hl,hl⟩

#check LieFunctionalReduction
end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
