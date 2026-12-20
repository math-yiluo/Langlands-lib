import Langlands.Endoscopy.Weighted.LocalExponential.MatrixChart
import Langlands.Analysis.UltrametricMatrixPower
import Langlands.Group.LieKolchin.Triangularization
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! # Small matrix realizations for spectrally small elements -/

noncomputable section

open Filter Topology NormedSpace Polynomial
open scoped Matrix Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.Weighted.LocalExp

private theorem exists_upperTriangular_conjugate {C : Type*} [Field C] [IsAlgClosed C] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) C),
      ∃ P Q : Matrix (Fin n) (Fin n) C, P * Q = 1 ∧ (Q * A * P).IsUpperTriangular := by
  open Langlands.Algebra.GradedHopf.Triangular Langlands.LieKolchin in
  intro n
  induction n with
  | zero =>
    intro A
    exact ⟨1, 1, Matrix.mul_one 1, fun i => i.elim0⟩
  | succ n ih =>
    intro A
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hAv : A *ᵥ v = c • v := by
      simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv.2
    let P₁ := stepP v i₀
    let Q₁ := stepQ v i₀
    have hQP : Q₁ * P₁ = 1 := stepQ_mul_stepP v i₀ hi₀
    have hPQ : P₁ * Q₁ = 1 := mul_eq_one_comm.mp hQP
    let B := Q₁ * A * P₁
    have hB0 (i : Fin n) : B i.succ 0 = 0 := by
      have hQv : Q₁ *ᵥ v = fun j => (Q₁ * P₁) j 0 := by
        ext j
        rw [mul_stepP_apply_zero]
      change (Q₁ * A * stepP v i₀) i.succ 0 = 0
      rw [mul_stepP_apply_zero, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hQv, hQP]
      simp [Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    obtain ⟨P₂, Q₂, hPQ₂, htri⟩ := ih (B.submatrix Fin.succ Fin.succ)
    refine ⟨P₁ * ext1 P₂, ext1 Q₂ * Q₁, ?_, fun i j hji => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ext1 P₂), ext1_mul, hPQ₂, ext1_one,
        Matrix.one_mul, hPQ]
    · have hE : ext1 Q₂ * Q₁ * A * (P₁ * ext1 P₂) = ext1 Q₂ * B * ext1 P₂ := by
        simp only [B, Matrix.mul_assoc]
      rw [hE]
      cases i using Fin.cases with
      | zero => exact absurd hji (Fin.not_lt_zero j)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact ext1_mul_mul_succ_zero Q₂ P₂ B hB0 i
        | succ j =>
          rw [ext1_mul_mul_succ_succ]
          exact htri (Fin.succ_lt_succ_iff.mp hji)

variable {K E : Type*} [NontriviallyNormedField K] [NormedField E] [NormedAlgebra K E]
  [IsAlgClosed E] {n : ℕ} {R : ℝ}

local notation "Mat" => Matrix (Fin n) (Fin n)

omit [IsAlgClosed E] in
private theorem triangular_shrink (hR : 0 < R) (B : Mat E) (hB : B.IsUpperTriangular)
    (hdiag : ∀ i, ‖B i i‖ < R) {c : E} (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) :
    ∃ P Q : Mat E, P * Q = 1 ∧ ‖Q * B * P‖ < R := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul ‖B‖
  rw [mul_zero] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hR)).exists
  let a := c ^ m
  have ha : a ≠ 0 := pow_ne_zero m (norm_pos_iff.mp hc)
  have ha' : ‖a‖ ≤ 1 := by rw [show a = c ^ m from rfl, norm_pow]; exact pow_le_one₀ hc.le hc'.le
  refine ⟨Matrix.diagonal (fun i => a ^ i.val), Matrix.diagonal (fun i => (a ^ i.val)⁻¹), ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    simp [ha, Matrix.diagonal_one]
  rw [Matrix.norm_lt_iff hR]
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (B i j), mul_assoc]
  rcases lt_trichotomy j i with hij | rfl | hij
  · rw [hB hij, zero_mul, norm_zero]
    exact hR
  · rw [inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    exact hdiag _
  · rw [mul_comm (a ^ i.val)⁻¹, ← pow_sub₀ _ ha (le_of_lt hij), norm_mul, norm_pow]
    have hb : ‖B‖ * ‖a‖ < R := by simpa only [a, norm_pow] using hm
    exact lt_of_le_of_lt (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm B)
      (pow_le_of_le_one (norm_nonneg _) ha' (Nat.sub_pos_of_lt hij).ne')
      (by positivity) (norm_nonneg _)) hb

private theorem exists_small_conjugate (hR : 0 < R) (A : Mat E)
    (h : ∀ t : E, A.charpoly.IsRoot t → ‖t‖ < R) {c : E} (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) :
    ∃ P Q : Mat E, P * Q = 1 ∧ ‖Q * A * P‖ < R := by
  obtain ⟨P, Q, hPQ, htri⟩ := exists_upperTriangular_conjugate n A
  have he : A.charpoly = (Q * A * P).charpoly := by
    rw [Matrix.charpoly_mul_comm (Q*A), ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hdiag (i : Fin n) : ‖(Q * A * P) i i‖ < R := by
    apply h
    rw [he, Matrix.charpoly_of_isUpperTriangular _ htri, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨S,T,hST,hsmall⟩ := triangular_shrink hR _ htri hdiag hc hc'
  refine ⟨P*S, T*Q, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc P, hST, mul_one, hPQ]
  · simpa only [mul_assoc] using hsmall

private theorem small_embedding (hR : 0 < R) (x : Mat K)
    (h : ∀ t : E, (x.charpoly.map (algebraMap K E)).IsRoot t → ‖t‖ < R) :
    ∃ f : Mat K →ₐ[K] Mat E, Function.Injective f ∧ ‖f x‖ < R := by
  obtain ⟨c,hc,hc'⟩ := NormedField.exists_norm_lt_one K
  have h0 : 0 < ‖algebraMap K E c‖ := by rwa [norm_algebraMap']
  have h1 : ‖algebraMap K E c‖ < 1 := by rwa [norm_algebraMap']
  obtain ⟨P,Q,hPQ,hz⟩ := exists_small_conjugate hR (x.map (algebraMap K E))
    (by rwa [Matrix.charpoly_map]) h0 h1
  have hQP := mul_eq_one_comm.mp hPQ
  let g : Mat K →ₐ[K] Mat E := (Algebra.ofId K E).mapMatrix
  let f : Mat K →ₐ[K] Mat E :=
    { toFun := fun a => Q * g a * P
      map_zero' := by simp
      map_add' := by intros; simp [mul_add, add_mul]
      map_one' := by simp [hQP]
      map_mul' := by
        intro a b
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc P Q, hPQ, one_mul]
      commutes' := by
        intro a
        rw [g.commutes, ← Algebra.commutes, mul_assoc, hQP, mul_one] }
  refine ⟨f, fun a b hab => ?_, hz⟩
  have h' := congrArg (fun u => P * u * Q) hab
  have hi : Function.Injective g := Matrix.map_injective (algebraMap K E).injective
  apply hi
  change P * (Q * g a * P) * Q = P * (Q * g b * P) * Q at h'
  simp only [← mul_assoc, hPQ, one_mul] at h'
  simpa only [mul_assoc, hPQ, mul_one] using h'

variable [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [IsUltrametricDist E]
  {p : ℕ} [Fact p.Prime]
  (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ m : ℕ, R ^ (m - 1) ≤ ‖(m.factorial : K)‖)
  (hp : ‖(p : K)‖ < 1)

attribute [local instance] UltrametricMatrix.isUltrametricDist

private local instance supRing : NormedRing (Mat E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Mat E)),
    (inferInstance : Ring (Mat E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra K (Mat E) :=
  { (inferInstance : Algebra K (Mat E)) with norm_smul_le := fun c X => (norm_smul c X).le }

include hR hR1 hb hp in
theorem forward_spectral (x : Mat K)
    (h : ∀ t : E, (x.charpoly.map (algebraMap K E)).IsRoot t → ‖t‖ < R) :
    ∃ y, HasSum (fun i : ℕ => (i.factorial : K)⁻¹ • x ^ i) y ∧
      Tendsto (fun m : ℕ => ((p : K) ^ m)⁻¹ • (y ^ (p ^ m) - 1)) atTop (𝓝 x) := by
  obtain ⟨f,hf,hx⟩ := small_embedding hR x h
  let : FiniteDimensional K f.range := FiniteDimensional.of_surjective
    f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let : CompleteSpace f.range := FiniteDimensional.complete K f.range
  exact forward_chart hR hR1 hb hp f.rangeRestrict (fun _ _ e => hf (congrArg Subtype.val e)) hx

include hR hR1 hb hp in
theorem inverse_spectral (y : Mat K)
    (h : ∀ t : E, ((y-1).charpoly.map (algebraMap K E)).IsRoot t → ‖t‖ < R) :
    ∃ x, HasSum (fun i : ℕ => (i.factorial : K)⁻¹ • x ^ i) y ∧
      Tendsto (fun m : ℕ => ((p : K) ^ m)⁻¹ • (y ^ (p ^ m) - 1)) atTop (𝓝 x) ∧
      Tendsto (fun m : ℕ => x ^ m) atTop (𝓝 0) := by
  obtain ⟨f,hf,hy⟩ := small_embedding hR (y-1) h
  let : FiniteDimensional K f.range := FiniteDimensional.of_surjective
    f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let : CompleteSpace f.range := FiniteDimensional.complete K f.range
  exact inverse_chart hR hR1 hb hp f.rangeRestrict (fun _ _ e => hf (congrArg Subtype.val e)) hy

end Langlands.Endoscopy.Weighted.LocalExp
