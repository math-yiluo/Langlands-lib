import Langlands.Representation.NormalizedIntertwining.Archimedean.RealFlagDifferential

/-! # One-dimensional coefficients for paired real flags -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic
open private blockRealUpperLie blockReal_mem_normalizer from
  Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (B : BlockShape n) (c : Fin B.length → ℂ) (z : Fin B.length → ℤ)
  (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (e : Fin n → ℤ) (he : ∀ i, e (σ i) = -e i)
  (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hP : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "K" => Q.levi.group.maximalCompact
local notation "Iₖ" => Q.levi.compactInclusion
local notation "G" => realTranslationMatrix σ hσ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "gₖ" => fun k : K => G (Iₖ k)

include he hG hQ in
private theorem compact_off (k : K) (i j : Fin n) (h : blockIndex B i ≠ blockIndex B j) :
    ((gₖ) k : Mat) i j = 0 := by
  have hLie : Q.lie = blockRealUpperLie σ hσ e := LieSubalgebra.ext _ _ fun X => hQ X
  have hK : ((Iₖ k : (glReal n).maximalCompact) : Langlands.GeneralLinear n ℝ) ∈
      (glReal n).complexLieNormalizer (blockRealUpperLie σ hσ e) := by
    rw [← hLie]
    exact k.1.2
  exact (mem_blockLeviSubgroup ℂ e).mp ((blockReal_mem_normalizer σ hσ e he _).mp hK) i j
    (fun hij => h (hG i j hij))

private def flagBlockDet (k : K) (a : Fin B.length) : ℂ :=
  (((gₖ) k : Mat).submatrix (B.index a) (B.index a)).det

private theorem block_one (a : Fin B.length) : flagBlockDet B σ hσ Q 1 a = 1 := by
  have ho : (((gₖ) 1 : Mat).submatrix (B.index a) (B.index a)) = 1 := by
    ext i j
    simp [Matrix.one_apply,(B.index a).injective.eq_iff]
  exact (congrArg Matrix.det ho).trans Matrix.det_one

include he hG hQ in
private theorem block_mul (k l : K) (a : Fin B.length) :
    flagBlockDet B σ hσ Q (k*l) a = flagBlockDet B σ hσ Q k a * flagBlockDet B σ hσ Q l a := by
  unfold flagBlockDet
  dsimp only
  rw [← Matrix.det_mul, map_mul,Subgroup.coe_mul,map_mul,Units.val_mul]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  rw [← Equiv.sum_comp B.indexEquiv,Fintype.sum_sigma,Finset.sum_eq_single a]
  · rfl
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro r _
    exact mul_eq_zero_of_left (compact_off B σ hσ e he hG Q hQ k (B.index a i) (B.index b r)
      (by rw [blockIndex_index,blockIndex_index]; exact Ne.symm hb)) _
  · simp

include he hG hQ in
private theorem det_continuous : Continuous fun k : K => realFlagDet B z σ hσ (Iₖ k) := by
  refine continuous_finsetProd _ fun a _ => Continuous.zpow₀ ?_ _ ?_
  · apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hM : Continuous fun k : K => ((gₖ) k : Mat) := Units.continuous_val.comp
      ((continuous_realTranslationMatrix σ hσ).comp
        (continuous_subtype_val.comp Q.levi.continuous_compactInclusion))
    have hentry : Continuous fun M : Mat => M (B.index a i) (B.index a j) :=
      (continuous_apply _).comp (continuous_apply _)
    exact hentry.comp hM
  · intro k
    left
    change flagBlockDet B σ hσ Q k a ≠ 0
    have h := block_mul B σ hσ e he hG Q hQ k k⁻¹ a
    rw [mul_inv_cancel,block_one] at h
    exact left_ne_zero_of_mul_eq_one h.symm

include he hG hQ in
private theorem trace_ad (k : K) (X : Q.lie) :
    realFlagTrace B c σ hσ (Q.parabolicPair.ad k X).val = realFlagTrace B c σ hσ X.val := by
  change realFlagTrace B c σ hσ ((glReal n).complexAdjoint (Iₖ k) X.val) = _
  let U := (gₖ) k
  have h (M : Mat) : (∑ i, c (blockIndex B i) * ((U : Mat) * M) i i) =
      ∑ i, c (blockIndex B i) * (M * (U : Mat)) i i := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : blockIndex B i = blockIndex B j
    · rw [hij,mul_comm ((U : Mat) i j)]
    · have hz : (U : Mat) i j = 0 := compact_off B σ hσ e he hG Q hQ k i j hij
      simp [hz]
  unfold realFlagTrace
  rw [glRealPairedLieMatrix_adjoint, mul_assoc]
  change (∑ i, c (blockIndex B i) * ((U : Mat) * (E X.val * (↑U⁻¹ : Mat))) i i) = _
  rw [h, mul_assoc, Units.inv_mul, mul_one]

/-- The compact action on the coefficient line. -/
private def detAction (he : ∀ i, e (σ i) = -e i)
    (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j)
    (hQ : ∀ X, X ∈ Q.lie ↔ (E X).BlockTriangular (OrderDual.toDual ∘ e)) :
    Representation ℂ K ℂ where
  toFun k := realFlagDet B z σ hσ (Iₖ k) • LinearMap.id
  map_one' := by
    change (∏ a, flagBlockDet B σ hσ Q 1 a ^ z a) • LinearMap.id = _
    simp [block_one]; rfl
  map_mul' k l := by
    have h : realFlagDet B z σ hσ (Iₖ (k*l)) =
        realFlagDet B z σ hσ (Iₖ k) * realFlagDet B z σ hσ (Iₖ l) := by
      change (∏ a, flagBlockDet B σ hσ Q (k*l) a ^ z a) =
        (∏ a, flagBlockDet B σ hσ Q k a ^ z a) * (∏ a, flagBlockDet B σ hσ Q l a ^ z a)
      simp only [block_mul B σ hσ e he hG Q hQ,mul_zpow,Finset.prod_mul_distrib]
    rw [h]
    ext
    simp [mul_comm]

private def traceAction (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j)
    (hP : ∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) = blockDiagonalPart ℂ e (E X.val)) :
    Q.lie →ₗ⁅ℂ⁆ Module.End ℂ ℂ where
  toFun X := realFlagLeviCharacter B c σ hσ e Q hP hG (Q.projection X) • LinearMap.id
  map_add' X Y := by simp [add_smul]
  map_smul' r X := by simp [mul_smul]
  map_lie' {X Y} := by
    ext
    simp [LieRing.of_associative_ring_bracket, mul_comm]

private theorem traceAction_apply (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j)
    (hP : ∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) = blockDiagonalPart ℂ e (E X.val))
    (X : Q.lie) (v : ℂ) : traceAction B c σ hσ e Q hG hP X v = realFlagTrace B c σ hσ X.val * v := by
  change realFlagLeviCharacter B c σ hσ e Q hP hG (Q.projection X) * v = _
  rw [realFlagLeviCharacter_projection]

/-- The coefficient with prescribed integral compact powers and compatible complex differential. -/
def realFlagCoefficient (he : ∀ i, e (σ i) = -e i)
    (hG : ∀ i j, e i = e j → blockIndex B i = blockIndex B j)
    (hQ : ∀ X, X ∈ Q.lie ↔ (E X).BlockTriangular (OrderDual.toDual ∘ e))
    (hP : ∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) = blockDiagonalPart ℂ e (E X.val))
    (hc : RealFlagIntegral B c z σ) : ModuleRep.{0,0,0} Q.parabolicPair where
  Space := ℂ
  groupAction := detAction B z σ hσ e Q he hG hQ
  lieAction := traceAction B c σ hσ e Q hG hP
  isGKModule := by
    refine ⟨fun _ => by unfold FiniteVectors.IsFiniteVector; infer_instance, ?_, ?_, ?_⟩
    · intro v ℓ
      exact ℓ.continuous_of_finiteDimensional.comp
        ((det_continuous B z σ hσ e he hG Q hQ).mul (continuous_const (y := v)))
    · intro γ X h v ℓ
      rw [traceAction_apply]
      have hd := realFlagDifferential B c z σ hσ hc (fun t => Iₖ (γ t)) X.val h
      change HasDerivAt (fun t => ℓ (realFlagDet B z σ hσ (Iₖ (γ t)) • v))
        (ℓ (realFlagTrace B c σ hσ X.val • v)) 0
      simp only [map_smul]
      exact hd.mul_const (ℓ v)
    · intro k X v
      rw [traceAction_apply,traceAction_apply,trace_ad B c σ hσ e he hG Q hQ]
      exact mul_left_comm _ _ _

/-- Existence of the parabolic and a line with both specified scalar actions. -/
def RealFlagCoefficientStatement : Prop :=
  (∀ i, e (σ i) = -e i) → (∀ i j, e i = e j → blockIndex B i = blockIndex B j) →
  RealFlagIntegral B c z σ → ∃ (Q : VoganThetaParabolic (glReal n)) (D : ModuleRep.{0,0,0} Q.parabolicPair),
    (∀ X, X ∈ Q.lie ↔ (E X).BlockTriangular (OrderDual.toDual ∘ e)) ∧
    (∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) = blockDiagonalPart ℂ e (E X.val)) ∧
    Nonempty (D.Space ≃ₗ[ℂ] ℂ) ∧
    (∀ k v, D.groupAction k v = realFlagDet B z σ hσ (Q.levi.compactInclusion k) • v) ∧
    (∀ X v, D.lieAction X v = realFlagTrace B c σ hσ X.val • v)

theorem realFlagCoefficient_exists : RealFlagCoefficientStatement B c z σ hσ e := by
  intro he hG hc
  obtain ⟨Q,hQ,hP⟩ := blockRealThetaParabolic n σ hσ e he
  exact ⟨Q,realFlagCoefficient B c z σ hσ e Q he hG hQ hP hc,hQ,hP,⟨LinearEquiv.refl ℂ ℂ⟩,
    fun _ _ => rfl,traceAction_apply B c σ hσ e Q hG hP⟩

#check RealFlagCoefficientStatement
end Langlands.NormalizedIntertwining.Archimedean
