import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDiagonalCartan
import Langlands.Representation.RealReductive.SplitComponent

/-! # The real symmetric-space dimension in the multiplier-one Harris chart -/

noncomputable section

open Algebra NumberField Module
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "𝔤" => (S°).lieAlgebra
local notation "𝔭" => (S°).pSpace
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "mat" => harrisAmbientMatrices D C
local notation "d₀" => C.distinguished
local notation:max "r₀" τ:max => (if τ = d₀ then n - 1 else n)

private theorem signatureAdjoint_entry_of_hermitian {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : star X = X) (r : ℕ) (i j : Fin n) :
    signatureAdjoint n r X i j =
      (if i.val < r then 1 else -1) * X i j * (if j.val < r then 1 else -1) := by
  change (signatureMatrix n r * star X * signatureMatrix n r) i j = _
  rw [hX, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [Module.Finite ℚ A] in
private theorem pSpace_hermitian (X : 𝔭) :
    star (mat (X.val : B)) = mat (X.val : B) := by
  let : Module.Finite ℚ A := D.finite_rat
  have h : (S°).dagger (X.val : B) = (X.val : B) := X.property
  rw [← harrisIdentityComponent_dagger_matrices D C, h]

private theorem pSpace_entry_eq_zero (X : 𝔭) (τ : I) (i j : Fin n)
    (hij : i.val < r₀ τ ↔ j.val < r₀ τ) : mat (X.val : B) τ i j = 0 := by
  have h := congrArg (fun Y : M => Y τ i j) ((mem_harrisLie_matrices_iff D C).mp X.val.2).2
  change signatureAdjoint n (r₀ τ) (mat (X.val : B) τ) i j = -mat (X.val : B) τ i j at h
  rw [signatureAdjoint_entry_of_hermitian (congrFun (pSpace_hermitian D C X) τ)] at h
  by_cases hi : i.val < r₀ τ
  · have hj := hij.mp hi
    rw [ite_eq_left hi, ite_eq_left hj, one_mul, mul_one] at h
    linear_combination (1 / 2 : ℂ) * h
  · have hj := mt hij.mpr hi
    rw [ite_eq_right hi, ite_eq_right hj, neg_one_mul, mul_neg_one, neg_neg] at h
    linear_combination (1 / 2 : ℂ) * h

private def lastIndex (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

private theorem eq_lastIndex (hn : 0 < n) {i : Fin n} (hi : ¬ i.val < n - 1) :
    i = lastIndex hn := Fin.ext (by
  have := i.isLt
  change i.val = n - 1
  omega)

private def offDiagonalColumn : 𝔭 →ₗ[ℝ] (Fin (n - 1) → ℂ) where
  toFun X a := mat (X.val : B) d₀ (Fin.castLE (Nat.sub_le n 1) a)
    (lastIndex (Nat.zero_lt_of_lt D.rank_gt_one))
  map_add' X Y := by
    funext a
    change mat ((X.val : B) + (Y.val : B)) d₀ _ _ = _
    rw [map_add]
    rfl
  map_smul' c X := by
    funext a
    change mat (c • (X.val : B)) d₀ _ _ = _
    rw [map_smul]
    rfl

private def offDiagonalMatrices {ι : Type u} (d : ι) (z : Fin (n - 1) → ℂ) :
    ι → Matrix (Fin n) (Fin n) ℂ :=
  fun τ i j =>
    if τ = d then
      if hi : i.val < n - 1 then
        if j.val < n - 1 then 0 else z ⟨i.val, hi⟩
      else if hj : j.val < n - 1 then star (z ⟨j.val, hj⟩) else 0
    else 0

private theorem pSpace_matrices (X : 𝔭) :
    mat (X.val : B) = offDiagonalMatrices d₀ (offDiagonalColumn D C X) := by
  let z := offDiagonalColumn D C X
  have hcol (i j : Fin n) (hi : i.val < n - 1) (hj : ¬ j.val < n - 1) :
      mat (X.val : B) d₀ i j = z ⟨i.val, hi⟩ := by
    rw [eq_lastIndex (Nat.zero_lt_of_lt D.rank_gt_one) hj]
    rfl
  have hsymm (i j : Fin n) :
      star (mat (X.val : B) d₀ j i) = mat (X.val : B) d₀ i j :=
    congrArg (fun Y : M => Y d₀ i j) (pSpace_hermitian D C X)
  funext τ
  ext i j
  by_cases hτ : τ = d₀
  · subst τ
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · have h := pSpace_entry_eq_zero D C X d₀ i j (by simp [hi, hj])
      simp [offDiagonalMatrices, hi, hj, h]
    · simpa [offDiagonalMatrices, hi, hj, z] using hcol i j hi hj
    · rw [← hsymm i j, hcol j i hj hi]
      simp [offDiagonalMatrices, hi, hj, z]
    · have h := pSpace_entry_eq_zero D C X d₀ i j (by simp [hi, hj])
      simp [offDiagonalMatrices, hi, hj, h]
  · have h := pSpace_entry_eq_zero D C X τ i j (by simp [hτ, i.isLt, j.isLt])
    simp [offDiagonalMatrices, hτ, h]

private theorem offDiagonalMatrices_hermitian {ι : Type u} (d : ι) (z : Fin (n - 1) → ℂ) :
    star (offDiagonalMatrices d z) = offDiagonalMatrices d z := by
  funext τ
  ext i j
  change star (offDiagonalMatrices d z τ j i) = offDiagonalMatrices d z τ i j
  by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1 <;>
    by_cases hτ : τ = d <;> simp [offDiagonalMatrices, hτ, hi, hj]

private theorem offDiagonalMatrices_signatureSkew {ι : Type u} (d : ι) (z : Fin (n - 1) → ℂ) :
    harrisArchimedeanInvolution n ι d (offDiagonalMatrices d z) = -offDiagonalMatrices d z := by
  funext τ
  ext i j
  change signatureAdjoint n (if τ = d then n - 1 else n) (offDiagonalMatrices d z τ) i j =
    -offDiagonalMatrices d z τ i j
  rw [signatureAdjoint_entry_of_hermitian (congrFun (offDiagonalMatrices_hermitian d z) τ)]
  by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1 <;>
    by_cases hτ : τ = d <;> simp [offDiagonalMatrices, hτ, hi, hj]

/-- The Hermitian tangent space is parametrized by the last column at the distinguished place. -/
def harrisIdentityComponentPSpaceEquiv : 𝔭 ≃ₗ[ℝ] (Fin (n - 1) → ℂ) :=
  LinearEquiv.ofBijective (offDiagonalColumn D C) <| by
    constructor
    · intro X Y h
      apply Subtype.ext
      apply harrisIdentityComponent_lieMatrices_injective D C
      change mat (X.val : B) = mat (Y.val : B)
      rw [pSpace_matrices D C X, pSpace_matrices D C Y, h]
    · intro z
      let x : B := ((D.realMatrixEquiv C).symm (offDiagonalMatrices d₀ z), 0)
      have hx : mat x = offDiagonalMatrices d₀ z := (D.realMatrixEquiv C).apply_symm_apply _
      have hx𝔤 : x ∈ 𝔤 := (mem_harrisLie_matrices_iff D C).mpr
        ⟨rfl, by rw [hx, offDiagonalMatrices_signatureSkew d₀]⟩
      have hx𝔭 : (⟨x, hx𝔤⟩ : 𝔤) ∈ 𝔭 := by
        apply (S°).mem_pSpace.mpr
        apply SimilitudeAmbient.ext
        · apply (D.realMatrixEquiv C).injective
          change mat ((S°).dagger x) = mat x
          rw [harrisIdentityComponent_dagger_matrices D C, hx, offDiagonalMatrices_hermitian d₀]
        · exact harrisIdentityComponent_dagger_snd D C x
      refine ⟨⟨⟨x, hx𝔤⟩, hx𝔭⟩, funext fun a => ?_⟩
      let j := lastIndex (Nat.zero_lt_of_lt D.rank_gt_one)
      change mat x d₀ (Fin.castLE (Nat.sub_le n 1) a) j = z a
      rw [hx]
      simp [offDiagonalMatrices, a.isLt, j, lastIndex]

/-- The Hermitian tangent space has real dimension \(2(n-1)\). -/
theorem harrisIdentityComponent_finrank_pSpace : finrank ℝ 𝔭 = 2 * (n - 1) := by
  rw [(harrisIdentityComponentPSpaceEquiv D C).finrank_eq]
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

/-- The multiplier-one Lie algebra has no Hermitian central direction. -/
theorem harrisIdentityComponent_lieSplitComponent_eq_bot : (S°).lieSplitComponent = ⊥ := by
  refine le_antisymm (fun X hX => ?_) bot_le
  obtain ⟨hp, hc⟩ := (S°).mem_lieSplitComponent_iff_commute.mp hX
  have hn : X ∈ (𝔱).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro Y _
    have h : ⁅X, Y⁆ = 0 := Subtype.ext (sub_eq_zero.mpr (hc Y).eq)
    rw [h]
    exact (𝔱).zero_mem
  rw [harrisIdentityComponentTorus_normalizer D C] at hn
  have hk := (S°).mem_realKAlgebra.mp ((isCompactCartan_harrisIdentityComponentTorus D C).2 hn)
  have he : (X : B) = -(X : B) := hp.symm.trans hk
  have hz : (2 : ℝ) • (X : B) = 0 := by
    rw [two_smul]
    exact (congrArg ((X : B) + ·) he).trans (add_neg_cancel _)
  exact (Submodule.mem_bot ℝ).mpr (Subtype.ext ((smul_eq_zero.mp hz).resolve_left two_ne_zero))

/-- The exponent in the compact-Cartan character formula is \(n-1\). -/
theorem harrisIdentityComponent_characterSignExponent :
    (finrank ℝ 𝔭 - finrank ℝ (S°).lieSplitComponent) / 2 = n - 1 := by
  rw [harrisIdentityComponent_finrank_pSpace D C, harrisIdentityComponent_lieSplitComponent_eq_bot D C,
    finrank_bot, Nat.sub_zero]
  omega

end Langlands.RealReductive.Bridge
