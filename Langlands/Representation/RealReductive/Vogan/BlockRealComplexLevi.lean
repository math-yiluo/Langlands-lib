import Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The merged paired Levi is a complex general linear group -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.GroupScheme.GeneralLinear
open private matrixConjugation complexScalarMatrix blockRealUpperLie blockReal_mem_normalizer from
  Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable (r : ℕ)

local notation "I" => Fin (r + r)
local notation "A" => Matrix (Fin r) (Fin r) ℂ
local notation "C" => Matrix I I ℂ
local notation "R" => Matrix I I ℝ
local notation "idx" => (finSumFinEquiv : Fin r ⊕ Fin r ≃ I)

/-- The two equal blocks are exchanged by the underlying real structure. -/
def mergedComplexLeviPairing : Equiv.Perm I :=
  ((idx).symm.trans (Equiv.sumComm (Fin r) (Fin r))).trans idx

theorem mergedComplexLeviPairing_involutive : Function.Involutive (mergedComplexLeviPairing r) := by
  intro i
  obtain ⟨i, rfl⟩ := (idx).surjective i
  cases i <;> simp [mergedComplexLeviPairing, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

/-- The grading of the two opposite eigenspaces of the compact generator. -/
def mergedComplexLeviGrade (i : I) : ℤ :=
  ((idx).symm i).elim (fun _ => 1) (fun _ => -1)

theorem mergedComplexLeviGrade_reversed (i : I) :
    mergedComplexLeviGrade r (mergedComplexLeviPairing r i) = -mergedComplexLeviGrade r i := by
  obtain ⟨i, rfl⟩ := (idx).surjective i
  cases i <;> simp [mergedComplexLeviPairing, mergedComplexLeviGrade,
    -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r
local notation "e" => mergedComplexLeviGrade r
local notation "B" => blockPairedBasisUnit σ hσ

private def complexLeviDouble : A →+* Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ where
  toFun X := Matrix.fromBlocks X 0 0 (X.map (starRingEnd ℂ))
  map_one' := by simp [Matrix.fromBlocks_one, Matrix.map_one]
  map_zero' := by simp [Matrix.fromBlocks_zero]
  map_add' X Y := by
    rw [Matrix.fromBlocks_add, zero_add]
    congr 1
    ext i j
    simp
  map_mul' X Y := by rw [Matrix.fromBlocks_multiply]; simp

/-- A complex matrix together with its conjugate on the matching block. -/
def complexLeviDoubleChart : A →+* C :=
  (Matrix.reindexAlgEquiv ℂ ℂ idx).toRingHom.comp (complexLeviDouble r)

private def complexLeviPositiveBlock (X : C) : A :=
  X.submatrix (fun i => idx (Sum.inl i)) (fun j => idx (Sum.inl j))

private theorem complexLeviPositiveBlock_double (X : A) :
    complexLeviPositiveBlock r (complexLeviDoubleChart r X) = X := by
  ext i j
  change ((Matrix.reindexAlgEquiv ℂ ℂ idx) (Matrix.fromBlocks X 0 0 (X.map (starRingEnd ℂ)))) _ _ = _
  simp

private theorem complexLeviDoubleChart_real (X : A) :
    IsRealUnderBlockReversal σ (complexLeviDoubleChart r X) := by
  intro i j
  obtain ⟨i, rfl⟩ := (idx).surjective i
  obtain ⟨j, rfl⟩ := (idx).surjective j
  cases i <;> cases j <;> simp [complexLeviDoubleChart, complexLeviDouble, mergedComplexLeviPairing,
    -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

private theorem complexLeviDoubleChart_blockDiagonal (X : A) :
    ∀ i j, e i ≠ e j → complexLeviDoubleChart r X i j = 0 := by
  intro i j
  obtain ⟨i, rfl⟩ := (idx).surjective i
  obtain ⟨j, rfl⟩ := (idx).surjective j
  cases i <;> cases j <;> simp [complexLeviDoubleChart, complexLeviDouble, mergedComplexLeviGrade,
    -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

private theorem complexLeviDoubleChart_of_real (M : C) (hM : IsRealUnderBlockReversal σ M)
    (hDiag : ∀ i j, e i ≠ e j → M i j = 0) :
    complexLeviDoubleChart r (complexLeviPositiveBlock r M) = M := by
  ext i j
  obtain ⟨i, rfl⟩ := (idx).surjective i
  obtain ⟨j, rfl⟩ := (idx).surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [complexLeviDoubleChart, complexLeviDouble, complexLeviPositiveBlock,
        -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    | inr j =>
      have h := hDiag (idx (Sum.inl i)) (idx (Sum.inr j)) (by
        simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
      simp [complexLeviDoubleChart, complexLeviDouble, h, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  | inr i =>
    cases j with
    | inl j =>
      have h := hDiag (idx (Sum.inr i)) (idx (Sum.inl j)) (by
        simp [mergedComplexLeviGrade, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
      simp [complexLeviDoubleChart, complexLeviDouble, h, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    | inr j =>
      simpa [complexLeviDoubleChart, complexLeviDouble, complexLeviPositiveBlock,
        mergedComplexLeviPairing, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right] using
        hM (idx (Sum.inr i)) (idx (Sum.inr j))

private def pairedRealLeviChart : R →+* C :=
  (matrixConjugation B⁻¹).toRingHom.comp complexScalarMatrix

private theorem pairedRealLeviChart_apply (X : R) :
    pairedRealLeviChart r X = (↑B⁻¹ : C) * X.map Complex.ofReal * (B : C) := by
  change (↑B⁻¹ : C) * X.map Complex.ofReal * (↑((B⁻¹)⁻¹) : C) = _
  rw [inv_inv]

private theorem pairedRealLeviChart_injective : Function.Injective (pairedRealLeviChart r) := by
  intro X Y h
  have h' := (matrixConjugation B⁻¹).injective h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : C => M i j) h')

private def realComplexLeviValue (X : A) : R :=
  ((B : C) * complexLeviDoubleChart r X * (↑B⁻¹ : C)).map Complex.re

private theorem pairedRealLeviChart_realComplexLeviValue (X : A) :
    pairedRealLeviChart r (realComplexLeviValue r X) = complexLeviDoubleChart r X := by
  obtain ⟨Y, hY⟩ := (blockPairedRealCoordinates I σ hσ (complexLeviDoubleChart r X)).mp
    (complexLeviDoubleChart_real r X)
  have hY' : (B : C) * complexLeviDoubleChart r X * (↑B⁻¹ : C) = Y.map Complex.ofReal := by
    rw [← hY]
    simp [mul_assoc]
  have hReal : realComplexLeviValue r X = Y := by
    unfold realComplexLeviValue
    rw [hY']
    ext i j
    simp
  rw [hReal, pairedRealLeviChart_apply, hY]

private def realComplexLeviEmbedding : A →+* R where
  toFun := realComplexLeviValue r
  map_zero' := by
    apply pairedRealLeviChart_injective r
    rw [pairedRealLeviChart_realComplexLeviValue, map_zero, map_zero]
  map_one' := by
    apply pairedRealLeviChart_injective r
    rw [pairedRealLeviChart_realComplexLeviValue, map_one, map_one]
  map_add' X Y := by
    apply pairedRealLeviChart_injective r
    rw [pairedRealLeviChart_realComplexLeviValue, map_add (pairedRealLeviChart r),
      pairedRealLeviChart_realComplexLeviValue, pairedRealLeviChart_realComplexLeviValue, map_add]
  map_mul' X Y := by
    apply pairedRealLeviChart_injective r
    rw [pairedRealLeviChart_realComplexLeviValue, map_mul (pairedRealLeviChart r),
      pairedRealLeviChart_realComplexLeviValue, pairedRealLeviChart_realComplexLeviValue, map_mul]

private theorem realComplexLeviEmbedding_injective : Function.Injective (realComplexLeviEmbedding r) := by
  intro X Y h
  have h' := congrArg (pairedRealLeviChart r) h
  change pairedRealLeviChart r (realComplexLeviValue r X) =
    pairedRealLeviChart r (realComplexLeviValue r Y) at h'
  rw [pairedRealLeviChart_realComplexLeviValue, pairedRealLeviChart_realComplexLeviValue] at h'
  simpa only [complexLeviPositiveBlock_double] using congrArg (complexLeviPositiveBlock r) h'

private theorem realComplexLeviEmbedding_chart (g : Langlands.GeneralLinear r ℂ) :
    (glRealPairedMatrixUnit σ hσ (Units.map (realComplexLeviEmbedding r).toMonoidHom g) : C) =
      complexLeviDoubleChart r (g : A) := by
  rw [glRealPairedMatrixUnit_val, ← pairedRealLeviChart_apply]
  exact pairedRealLeviChart_realComplexLeviValue r _

private theorem pairedUnit_mem_range (g : Langlands.GeneralLinear (r + r) ℝ)
    (hg : glRealPairedMatrixUnit σ hσ g ∈ blockLeviSubgroup ℂ e) :
    ∃ z : Langlands.GeneralLinear r ℂ, Units.map (realComplexLeviEmbedding r).toMonoidHom z = g := by
  let u := glRealPairedMatrixUnit σ hσ g
  have hu : IsRealUnderBlockReversal σ (u : C) :=
    (blockPairedRealCoordinates I σ hσ u).mpr ⟨g, rfl⟩
  have hui : IsRealUnderBlockReversal σ (↑(u⁻¹) : C) := by
    rw [show u⁻¹ = glRealPairedMatrixUnit σ hσ g⁻¹ from (glRealPairedMatrixUnit_inv σ hσ g).symm]
    exact (blockPairedRealCoordinates I σ hσ _).mpr ⟨↑(g⁻¹), rfl⟩
  have hChart := complexLeviDoubleChart_of_real r (u : C) hu ((mem_blockLeviSubgroup ℂ e).mp hg)
  have hChartInv := complexLeviDoubleChart_of_real r (↑(u⁻¹) : C) hui
    ((mem_blockLeviSubgroup ℂ e).mp ((blockLeviSubgroup ℂ e).inv_mem hg))
  have hInj : Function.Injective (complexLeviDoubleChart r) :=
    (show Function.LeftInverse (complexLeviPositiveBlock r) (complexLeviDoubleChart r) from
      complexLeviPositiveBlock_double r).injective
  let z : Langlands.GeneralLinear r ℂ :=
    { val := complexLeviPositiveBlock r u
      inv := complexLeviPositiveBlock r (↑(u⁻¹) : C)
      val_inv := by
        apply hInj
        rw [map_mul, hChart, hChartInv, Units.mul_inv, map_one]
      inv_val := by
        apply hInj
        rw [map_mul, hChart, hChartInv, Units.inv_mul, map_one] }
  refine ⟨z, Units.ext ?_⟩
  apply pairedRealLeviChart_injective r
  change pairedRealLeviChart r (realComplexLeviValue r (z : A)) = pairedRealLeviChart r (g : R)
  rw [pairedRealLeviChart_realComplexLeviValue, pairedRealLeviChart_apply]
  exact hChart

private theorem complexLeviDoubleChart_continuous : Continuous (complexLeviDoubleChart r) := by
  apply continuous_matrix
  intro i j
  obtain ⟨i, rfl⟩ := (idx).surjective i
  obtain ⟨j, rfl⟩ := (idx).surjective j
  change Continuous (fun X : A => (Matrix.fromBlocks X 0 0 (X.map (starRingEnd ℂ)))
    ((idx).symm (idx i)) ((idx).symm (idx j)))
  simp only [Equiv.symm_apply_apply]
  cases i <;> cases j
  · exact continuous_apply_apply _ _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_star.comp (continuous_apply_apply _ _)

private theorem realComplexLeviEmbedding_continuous : Continuous (realComplexLeviEmbedding r) :=
  continuous_matrix fun i j => Complex.continuous_re.comp <| (continuous_apply_apply i j).comp <|
    (continuous_const.mul (complexLeviDoubleChart_continuous r)).mul continuous_const

private theorem pairedRealLeviChart_continuous : Continuous (pairedRealLeviChart r) := by
  have h : Continuous (fun X : R => X.map Complex.ofReal) :=
    continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  change Continuous (fun X => pairedRealLeviChart r X)
  simp_rw [pairedRealLeviChart_apply]
  exact (continuous_const.mul h).mul continuous_const

private theorem complexLeviPositiveBlock_continuous : Continuous (complexLeviPositiveBlock r) :=
  continuous_matrix fun _ _ => continuous_apply_apply _ _

/-- In the merged paired flag the real normalizer is isomorphic to complex GL
of the size of one of the two blocks. -/
def BlockRealComplexLeviStatement : Prop :=
  ∀ (r : ℕ) (Q : VoganThetaParabolic (glReal (r + r))),
    (∀ X, X ∈ Q.lie ↔
      Matrix.BlockTriangular
        (glRealPairedLieMatrix (mergedComplexLeviPairing r) (mergedComplexLeviPairing_involutive r) X)
        (OrderDual.toDual ∘ mergedComplexLeviGrade r)) →
    Nonempty (Langlands.GeneralLinear r ℂ ≃ₜ* (glReal (r + r)).complexLieNormalizer Q.lie)

/-- The identification of the complex matrix group with the real Levi in the paired flag. -/
def mergedComplexLeviEquiv (Q : VoganThetaParabolic (glReal (r + r)))
    (hLie : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e)) :
    Langlands.GeneralLinear r ℂ ≃ₜ* (glReal (r + r)).complexLieNormalizer Q.lie := by
  have hQ : Q.lie = blockRealUpperLie (mergedComplexLeviPairing r) (mergedComplexLeviPairing_involutive r)
      (mergedComplexLeviGrade r) := by
    ext X
    exact hLie X
  have hz (g : Langlands.GeneralLinear r ℂ) :
      Units.map (realComplexLeviEmbedding r).toMonoidHom g ∈ (glReal (r + r)).complexLieNormalizer Q.lie := by
    rw [hQ, blockReal_mem_normalizer _ _ _ (mergedComplexLeviGrade_reversed r)]
    apply (mem_blockLeviSubgroup ℂ (mergedComplexLeviGrade r)).mpr
    rw [realComplexLeviEmbedding_chart]
    exact complexLeviDoubleChart_blockDiagonal r _
  let f := (Units.map (realComplexLeviEmbedding r).toMonoidHom).codRestrict _ hz
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Units.ext
      exact realComplexLeviEmbedding_injective r
        (congrArg (fun u : (glReal (r + r)).complexLieNormalizer Q.lie =>
          ((u : Langlands.GeneralLinear (r + r) ℝ) : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)) h)
    · intro g
      let u : Langlands.GeneralLinear (r + r) ℝ := g
      have hg : u ∈ (glReal (r + r)).complexLieNormalizer Q.lie := g.property
      rw [hQ, blockReal_mem_normalizer _ _ _ (mergedComplexLeviGrade_reversed r)] at hg
      obtain ⟨z, hz⟩ := pairedUnit_mem_range r u hg
      exact ⟨z, Subtype.ext hz⟩
  let E := MulEquiv.ofBijective f hf
  refine { __ := E, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    exact Units.continuous_iff.mpr
      ⟨(realComplexLeviEmbedding_continuous r).comp Units.continuous_val,
        (realComplexLeviEmbedding_continuous r).comp Units.continuous_coe_inv⟩
  · have hVal (g : (glReal (r + r)).complexLieNormalizer Q.lie) :
        (E.symm g : Matrix (Fin r) (Fin r) ℂ) =
          complexLeviPositiveBlock r (pairedRealLeviChart r
            ((g : Langlands.GeneralLinear (r + r) ℝ) : Matrix (Fin (r + r)) (Fin (r + r)) ℝ)) := by
      have h := realComplexLeviEmbedding_chart r (E.symm g)
      have hE := congrArg Subtype.val (E.apply_symm_apply g)
      change Units.map (realComplexLeviEmbedding r).toMonoidHom (E.symm g) =
        (g : Langlands.GeneralLinear (r + r) ℝ) at hE
      rw [hE, glRealPairedMatrixUnit_val, ← pairedRealLeviChart_apply] at h
      rw [h, complexLeviPositiveBlock_double]
    have hCont : Continuous (fun g => (E.symm g : Matrix (Fin r) (Fin r) ℂ)) := by
      simp_rw [hVal]
      exact (complexLeviPositiveBlock_continuous r).comp ((pairedRealLeviChart_continuous r).comp
        (Units.continuous_val.comp continuous_subtype_val))
    refine Units.continuous_iff.mpr ⟨hCont, ?_⟩
    change Continuous (fun g => (↑((E.symm g)⁻¹) : Matrix (Fin r) (Fin r) ℂ))
    simp_rw [← map_inv]
    exact hCont.comp continuous_inv

theorem mergedComplexLeviEquiv_pairedMatrix (Q : VoganThetaParabolic (glReal (r + r)))
    (hLie : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
    (g : Langlands.GeneralLinear r ℂ) :
    (glRealPairedMatrixUnit σ hσ ((mergedComplexLeviEquiv r Q hLie g :
      (glReal (r + r)).complexLieNormalizer Q.lie) : Langlands.GeneralLinear (r + r) ℝ) : C) =
        complexLeviDoubleChart r (g : A) :=
  realComplexLeviEmbedding_chart r g

theorem blockRealComplexLevi : BlockRealComplexLeviStatement :=
  fun r Q hLie => ⟨mergedComplexLeviEquiv r Q hLie⟩

#check BlockRealComplexLeviStatement

end Langlands.RealReductive
