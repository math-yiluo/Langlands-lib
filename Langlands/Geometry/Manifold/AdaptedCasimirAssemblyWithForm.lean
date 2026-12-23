import Langlands.Geometry.Manifold.AdaptedCasimirAssembly
import Langlands.Algebra.SignedCartanCasimirWithForm

/-! # The adapted Casimir and the trace form

The signed sum for a finite family of smooth matrix representations with jointly
injective differentials and a compatible involution is the Casimir of the
complexified trace form on the Lie algebra.
-/

noncomputable section

universe u w

open scoped Manifold ContDiff TensorProduct Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold.AdaptedCasimirAssembly

open Langlands.Geometry.Manifold.MatrixCoefficientLie

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {G : Type w} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {𝕜 : Type*} [RCLike 𝕜] {N : Type*} [Fintype N] [DecidableEq N]

variable {ι : Type*} [Fintype ι] {𝕜' : ι → Type*} [∀ v, RCLike (𝕜' v)]
  {N' : ι → Type*} [∀ v, Fintype (N' v)] [∀ v, DecidableEq (N' v)]

/-- **Assembly of the adapted Casimir element.** -/
theorem exists_adapted_casimir_with_form (φ : ∀ v, G →* Matrix (N' v) (N' v) (𝕜' v))
    (hφ : ∀ v a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, 𝕜' v) ∞ (fun g => φ v g a b))
    (θ : G → G) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ) (hθθ : ∀ g, θ (θ g) = g)
    (hθ1 : θ 1 = 1) (hθφ : ∀ v g, φ v (θ g) * (φ v g)ᴴ = 1)
    (hinj : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      (∀ v, matrixDifferential 𝓘(ℝ, E) (φ v) X = 0) → X = 0)
    (K : Set G) (hK : ∀ g, θ g = g → g ∈ K) :
    letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    letI : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    ∃ (n : ℕ) (X : Fin n → GroupLieAlgebra 𝓘(ℝ, E) G) (J : Finset (Fin n)),
      Submodule.span ℝ (Set.range X) = ⊤ ∧
      (∀ j ∈ J, ∃ c : ℝ → G, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c ∧ c 0 = 1 ∧ (∀ t : ℝ, c t ∈ K) ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = X j) ∧
      Langlands.Algebra.SignedCartanCasimir.IsComplexCasimir (traceForm (E := E) φ)
        (∑ i, UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
            ((1 : ℂ) ⊗ₜ[ℝ] X i) ^ 2 -
          (2 : ℂ) • ∑ j ∈ J, UniversalEnvelopingAlgebra.ι ℂ
            (L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ((1 : ℂ) ⊗ₜ[ℝ] X j) ^ 2) := by
  let : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let D := fun v => matrixDifferential 𝓘(ℝ, E) (φ v)
  let dθ : GroupLieAlgebra 𝓘(ℝ, E) G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ 1
  have hDθ (v : ι) (X : GroupLieAlgebra 𝓘(ℝ, E) G) : D v (dθ X) = -(D v X)ᴴ :=
    matrixDifferential_theta (φ v) (hφ v) θ hθ hθ1 (hθφ v) X
  have hdθdθ (X : GroupLieAlgebra 𝓘(ℝ, E) G) : dθ (dθ X) = X := by
    apply sub_eq_zero.mp
    apply hinj
    intro v
    change D v (dθ (dθ X) - X) = 0
    rw [map_sub, hDθ, hDθ]
    simp
  let s : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G := -(dθ : _ →ₗ[ℝ] _)
  have hs_apply (X : GroupLieAlgebra 𝓘(ℝ, E) G) : s X = -dθ X := rfl
  have hDs (v : ι) (X : GroupLieAlgebra 𝓘(ℝ, E) G) : D v (s X) = (D v X)ᴴ := by
    rw [hs_apply, map_neg, hDθ, neg_neg]
  let B := traceForm (E := E) (G := G) φ
  have hsymm : ∀ X Y, B X Y = B Y X := by
    intro X Y
    simp only [B, traceForm_apply]
    exact Finset.sum_congr rfl fun v _ => by rw [Matrix.trace_mul_comm]
  have hInv : ∀ X Y Z, B ⁅X, Y⁆ Z = B X ⁅Y, Z⁆ := by
    intro X Y Z
    simp only [B, traceForm_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [matrixDifferential_lie (I := 𝓘(ℝ, E)) (φ v) (hφ v),
      matrixDifferential_lie (I := 𝓘(ℝ, E)) (φ v) (hφ v)]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    set A := matrixDifferential 𝓘(ℝ, E) (φ v) X
    set A' := matrixDifferential 𝓘(ℝ, E) (φ v) Y
    set A'' := matrixDifferential 𝓘(ℝ, E) (φ v) Z
    rw [Matrix.mul_assoc A A' A'', Matrix.mul_assoc A' A A'', Matrix.trace_mul_comm A',
      Matrix.mul_assoc]
  have hs : ∀ X, s (s X) = X := by
    intro X
    rw [hs_apply, hs_apply, map_neg, neg_neg, hdθdθ]
  have hBs : ∀ X Y, B (s X) (s Y) = B X Y := by
    intro X Y
    simp only [B, traceForm_apply]
    apply Finset.sum_congr rfl
    intro v _
    change RCLike.re (Matrix.trace (D v (s X) * D v (s Y))) =
      RCLike.re (Matrix.trace (D v X * D v Y))
    rw [hDs, hDs, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, RCLike.star_def,
      RCLike.conj_re, Matrix.trace_mul_comm]
  have hpos : ∀ X, X ≠ 0 → 0 < B X (s X) := by
    intro X hX
    simp only [B, traceForm_apply]
    have hne : ∃ v, D v X ≠ 0 := by
      by_contra h
      push Not at h
      exact hX (hinj X h)
    obtain ⟨v, hv⟩ := hne
    refine Finset.sum_pos' (fun w _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
    · change 0 ≤ RCLike.re (Matrix.trace (D w X * D w (s X)))
      rw [hDs, re_trace_mul_conjTranspose]
      positivity
    · change 0 < RCLike.re (Matrix.trace (D v X * D v (s X)))
      rw [hDs]
      exact re_trace_mul_conjTranspose_pos _ hv
  obtain ⟨n, X, J, hspan, hJ, hcent⟩ :=
    Langlands.Algebra.SignedCartanCasimir.exists_signed_casimir_with_form B hsymm hInv s hs hBs hpos
  refine ⟨n, X, J, hspan, ?_, hcent⟩
  intro j hj
  have hfix : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ 1 (X j) = X j := by
    have h := hJ j hj
    rw [hs_apply, neg_inj] at h
    exact h
  obtain ⟨c, hc, hc0, hcfix, hcv⟩ :=
    InvolutionFixedCurve.exists_contMDiff_curve_fixed θ hθ hθθ 1 hθ1 (X j) hfix
  exact ⟨c, hc, hc0, fun t => hK _ (hcfix t), hcv⟩

end Langlands.Geometry.Manifold.AdaptedCasimirAssembly
