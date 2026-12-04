import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Conjugacy invariance of the Harris centralizer signs -/

noncomputable section

open NumberField Algebra Module Matrix
open scoped Classical BigOperators TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section Signature

variable {n : ℕ}

local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "V₀" => (Fin n → ℂ)

private def signatureValue (r : ℕ) (x : V₀) : ℝ :=
  (dotProduct (star x) (signatureMatrix n r *ᵥ x)).re

private theorem signatureValue_mulVec (r : ℕ) (u : M₀ˣ) (ν : ℝ)
    (hu : (u : M₀) * signatureAdjoint n r u.val = algebraMap ℝ M₀ ν) (x : V₀) :
    signatureValue r (u.val *ᵥ x) = ν * signatureValue r x := by
  let J := signatureMatrix n r
  have hJ : J * J = 1 := signatureMatrix_sq n r
  have hadj : signatureAdjoint n r u.val * u.val = algebraMap ℝ M₀ ν := by
    have h := calc
        signatureAdjoint n r u.val =
          ((u⁻¹ : M₀ˣ) : M₀) * (u.val * signatureAdjoint n r u.val) := by
            rw [← mul_assoc, u.inv_mul, one_mul]
        _ = ((u⁻¹ : M₀ˣ) : M₀) * algebraMap ℝ M₀ ν := by rw [hu]
    rw [h, mul_assoc, Algebra.commutes ν u.val, ← mul_assoc, u.inv_mul, one_mul]
  change (J * u.val.conjTranspose * J) * u.val = _ at hadj
  have hgram : u.val.conjTranspose * J * u.val = ν • J := by
    have h := congrArg (J * ·) hadj
    calc
      _ = J * ((J * u.val.conjTranspose * J) * u.val) := by
        rw [show J * ((J * u.val.conjTranspose * J) * u.val) =
          (J * J) * u.val.conjTranspose * J * u.val by simp only [mul_assoc]]
        rw [hJ, one_mul]
      _ = J * algebraMap ℝ M₀ ν := h
      _ = _ := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  unfold signatureValue
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, dotProduct_smul] <;>
    exact map_smul Complex.reCLM ν _

private theorem exists_positive_eigenvector (hn : 0 < n) (r : ℕ) (hr : r = n - 1 ∨ r = n)
    (g : M₀) (hss : Module.End.IsSemisimple g.toLin') (z : ℂ)
    (hm : 1 < g.charpoly.rootMultiplicity z) :
    ∃ x : V₀, g *ᵥ x = z • x ∧ 0 < signatureValue r x := by
  let W := Module.End.eigenspace g.toLin' z
  let j : Fin n := ⟨n - 1, by omega⟩
  let L : W →ₗ[ℂ] ℂ := (LinearMap.proj j).comp W.subtype
  have hW : 1 < finrank ℂ W := by
    have h := LinearMap.finrank_maxGenEigenspace_eq g.toLin' z
    rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Matrix.charpoly_toLin'] at h
    change 1 < finrank ℂ (Module.End.eigenspace g.toLin' z)
    rwa [h]
  have hk : L.ker ≠ ⊥ := by
    intro h
    have hl := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_self] at hl
    exact (not_le_of_gt hW) hl
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff L.ker).mp hk
  let x : V₀ := y.val
  have hxj : x j = 0 := LinearMap.mem_ker.mp hy
  have hx0 : x ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hJ : signatureMatrix n r *ᵥ x = x := by
    funext i
    rw [signatureMatrix, Matrix.mulVec_diagonal]
    by_cases hi : i.val < r
    · rw [if_pos hi, one_mul]
    · have he : i = j := Fin.ext (by
        have hi' := i.isLt
        change i.val = n - 1
        rcases hr with rfl | rfl <;> omega)
      rw [he, hxj, mul_zero]
  have hnorm : signatureValue r x = ∑ i : Fin n, Complex.normSq (x i) := by
    unfold signatureValue
    rw [hJ]
    change Complex.reCLM (∑ i : Fin n, star (x i) * x i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (star (x i)) (x i), Complex.star_def, Complex.mul_conj] <;> rfl
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  refine ⟨x, Module.End.mem_eigenspace_iff.mp y.property, ?_⟩
  rw [hnorm]
  exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (x k))
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

end Signature

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "r" τ:max => (if τ = C.distinguished then n - 1 else n)
local notation "m" γ:max τ:max => pointMatrices D C γ τ

private abbrev hasNegativeEigenvector (γ : G) (τ : I) (z : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, m γ τ *ᵥ x = z • x ∧ signatureValue (r τ) x < 0

private theorem hasNegativeEigenvector_of_isConj {γ δ : G} (hγ : IsSemisimple D C γ)
    (hconj : IsConj γ δ) (τ : I) (z : ℂ) (hm : 1 < (m γ τ).charpoly.rootMultiplicity z)
    (h : hasNegativeEigenvector D C γ τ z) : hasNegativeEigenvector D C δ τ z := by
  obtain ⟨k, hk⟩ := isConj_iff.mp hconj
  let u := pointMatrixUnitAt D C k τ
  have hcomm : u.val * m γ τ = m δ τ * u.val := by
    have h' := congrArg (fun p : G => m p τ) (mul_inv_eq_iff_eq_mul.mp hk)
    simpa only [pointMatrices_mul, Pi.mul_apply, pointMatrixUnitAt_val, u] using h'
  have hsim : u.val * signatureAdjoint n (r τ) u.val = algebraMap ℝ M₀ (multiplier σ k : ℝ) :=
    congrFun (pointMatrices_similitude D C k) τ
  have heig (x : Fin n → ℂ) (hx : m γ τ *ᵥ x = z • x) :
      m δ τ *ᵥ (u.val *ᵥ x) = z • (u.val *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  rcases lt_or_gt_of_ne (multiplier σ k).ne_zero with hn | hp
  · have hr : r τ = n - 1 ∨ r τ = n := by split_ifs <;> simp
    obtain ⟨x, hx, hpos⟩ := exists_positive_eigenvector
      (Nat.zero_lt_of_lt D.rank_gt_one) (r τ) hr (m γ τ) (hγ τ) z hm
    refine ⟨u.val *ᵥ x, heig x hx, ?_⟩
    rw [signatureValue_mulVec _ _ _ hsim]
    exact mul_neg_of_neg_of_pos hn hpos
  · obtain ⟨x, hx, hneg⟩ := h
    refine ⟨u.val *ᵥ x, heig x hx, ?_⟩
    rw [signatureValue_mulVec _ _ _ hsim]
    exact mul_neg_of_pos_of_neg hp hneg

private theorem sum_fixed_root_multiplicities_eq {γ δ : G} (h : IsStablyConjugate D γ δ)
    (f : ℕ → ℕ) :
    (∑ τ : I, ∑ z ∈ (m γ τ).charpoly.roots.toFinset,
      if Complex.normSq z = (multiplier σ γ : ℝ) then f ((m γ τ).charpoly.rootMultiplicity z) else 0) =
    (∑ τ : I, ∑ z ∈ (m δ τ).charpoly.roots.toFinset,
      if Complex.normSq z = (multiplier σ δ : ℝ) then f ((m δ τ).charpoly.rootMultiplicity z) else 0) := by
  apply Finset.sum_congr rfl
  intro τ _
  rw [charpoly_eq_of_isStablyConjugate D C h τ, multiplier_eq_of_isStablyConjugate D h]

/-- The compact-inner-form sign is determined by the stable class. -/
theorem compactFormSign_eq_of_isStablyConjugate {γ δ : G} (h : IsStablyConjugate D γ δ) :
    compactFormSign D C γ = compactFormSign D C δ :=
  congrArg ((-1 : ℂ) ^ ·) (sum_fixed_root_multiplicities_eq D C h (fun k => (k / 2) * (k - k / 2)))

/-- The centralizer sign of a semisimple Harris point depends only on
its ordinary real conjugacy class. -/
theorem centralizerSign_eq_of_isConj {γ δ : G}
    (hγ : IsSemisimple D C γ) (hconj : IsConj γ δ) :
    centralizerSign D C γ = centralizerSign D C δ := by
  have hs := isStablyConjugate_of_isConj D hconj
  have hδ := isSemisimple_of_isStablyConjugate D C hs hγ
  have hp := charpoly_eq_of_isStablyConjugate D C hs
  have hν := multiplier_eq_of_isStablyConjugate D hs
  let sig (g : G) : ℕ :=
    ∑ τ : I, ∑ z ∈ (m g τ).charpoly.roots.toFinset,
      if Complex.normSq z = (multiplier σ g : ℝ) then
        if hasNegativeEigenvector D C g τ z then (m g τ).charpoly.rootMultiplicity z - 1 else 0
      else 0
  have hsig : sig γ = sig δ := by
    unfold sig
    apply Finset.sum_congr rfl
    intro τ _
    rw [hp τ]
    apply Finset.sum_congr rfl
    intro z _
    rw [hν]
    by_cases hm : 1 < (m δ τ).charpoly.rootMultiplicity z
    · have hm' : 1 < (m γ τ).charpoly.rootMultiplicity z := by rwa [hp τ]
      have he : hasNegativeEigenvector D C γ τ z ↔ hasNegativeEigenvector D C δ τ z :=
        ⟨hasNegativeEigenvector_of_isConj D C hγ hconj τ z hm',
          hasNegativeEigenvector_of_isConj D C hδ hconj.symm τ z hm⟩
      simp only [he]
    · have hzero : (m δ τ).charpoly.rootMultiplicity z - 1 = 0 :=
        Nat.sub_eq_zero_of_le (le_of_not_gt hm)
      simp only [hzero, ite_self]
  exact congrArg ((-1 : ℂ) ^ ·)
    (congrArg₂ Nat.add
      (sum_fixed_root_multiplicities_eq D C hs (fun k => (k / 2) * (k - k / 2))) hsig)

end Langlands.Shimura.KottwitzReal
