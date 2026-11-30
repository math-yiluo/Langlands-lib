import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Schur's lemma for a self-adjoint set of bounded operators

Let `S` be a set of bounded operators on a nonzero complex Hilbert space `E` that is closed under
taking adjoints and leaves no closed subspace other than `0` and `E` invariant. Then every bounded
operator commuting with every element of `S` is a scalar
(`exists_eq_scalar_of_commute_of_star_mem`). This is the argument of Folland, *A Course in
Abstract Harmonic Analysis*, Theorem 3.5(a), for the self-adjoint set of operators of a unitary
representation, here for an arbitrary self-adjoint set. The paired Markdown gives the argument. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A self-adjoint bounded operator commuting with an irreducible set of bounded operators is a
real scalar. Two distinct points of its spectrum would give, by continuous functional calculus,
two nonzero commuting operators with zero product; the kernel of the first would be a proper
nonzero closed invariant subspace. -/
theorem exists_eq_real_smul_of_isSelfAdjoint_of_commute [Nontrivial E] (S : Set (E →L[ℂ] E))
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ a ∈ S, ∀ w ∈ W, a w ∈ W) →
      W = ⊥ ∨ W = ⊤)
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hcomm : ∀ a ∈ S, Commute A a) :
    ∃ r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ E := by
  have hordered (x y : ℝ) (hx : x ∈ spectrum ℝ A) (hy : y ∈ spectrum ℝ A)
      (hxy : x < y) : False := by
    let t := (x + y) / 2
    have hxt : x < t := by dsimp [t]; linarith
    have hty : t < y := by dsimp [t]; linarith
    let f : ℝ → ℝ := fun s => max (t - s) 0
    let g : ℝ → ℝ := fun s => max (s - t) 0
    have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
    have hg : Continuous g := (continuous_id.sub continuous_const).max continuous_const
    have hfA : cfc f A ≠ 0 := by
      intro hz
      rw [← cfc_zero ℝ A] at hz
      have h := eqOn_of_cfc_eq_cfc hz hf.continuousOn continuousOn_const hA hx
      dsimp [f] at h
      rw [max_eq_left (sub_nonneg.mpr hxt.le)] at h
      exact (sub_ne_zero.mpr hxt.ne') h
    have hgA : cfc g A ≠ 0 := by
      intro hz
      rw [← cfc_zero ℝ A] at hz
      have h := eqOn_of_cfc_eq_cfc hz hg.continuousOn continuousOn_const hA hy
      dsimp [g] at h
      rw [max_eq_left (sub_nonneg.mpr hty.le)] at h
      exact (sub_ne_zero.mpr hty.ne') h
    have hfg : cfc f A * cfc g A = 0 := by
      rw [← cfc_mul f g A hf.continuousOn hg.continuousOn, ← cfc_zero ℝ A]
      apply cfc_congr
      intro s _
      rcases le_total s t with hst | hts
      · simp [g, max_eq_right (sub_nonpos.mpr hst)]
      · simp [f, max_eq_right (sub_nonpos.mpr hts)]
    have hinv : ∀ a ∈ S, ∀ v ∈ (cfc f A).ker, a v ∈ (cfc f A).ker := by
      intro a ha v hv
      change cfc f A v = 0 at hv
      change cfc f A (a v) = 0
      have h := (hA.commute_cfc (hcomm a ha) f).eq
      change (cfc f A * a) v = 0
      rw [h]
      change a (cfc f A v) = 0
      rw [hv, map_zero]
    rcases hirr _ (cfc f A).isClosed_ker hinv with hb | ht
    · apply hgA
      ext v
      have hv : cfc g A v ∈ (cfc f A).ker := by
        change (cfc f A * cfc g A) v = 0
        rw [hfg]
        rfl
      simpa [hb] using hv
    · exact hfA (ContinuousLinearMap.ext fun v =>
        LinearMap.congr_fun (LinearMap.ker_eq_top.mp ht) v)
  obtain ⟨x, hx⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  have hs : spectrum ℝ A ⊆ {x} := by
    intro y hy
    exact le_antisymm (le_of_not_gt (hordered x y hx hy))
      (le_of_not_gt (hordered y x hy hx))
  refine ⟨x, ?_⟩
  simpa [Algebra.algebraMap_eq_smul_one, Complex.coe_smul, ContinuousLinearMap.one_def] using
    CFC.eq_algebraMap_of_spectrum_subset_singleton A x hs hA

/-- **Schur's lemma for a self-adjoint set of bounded operators.** Let `S` be a set of bounded
operators on a nonzero complex Hilbert space `E`, closed under adjoints, whose only invariant
closed subspaces are `⊥` and `⊤`. A bounded operator commuting with every element of `S` is a
scalar multiple of the identity. -/
theorem exists_eq_scalar_of_commute_of_star_mem [Nontrivial E] (S : Set (E →L[ℂ] E))
    (hS : ∀ a ∈ S, star a ∈ S)
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ a ∈ S, ∀ w ∈ W, a w ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (B : E →L[ℂ] E) (hB : ∀ a ∈ S, Commute B a) :
    ∃ c : ℂ, B = c • ContinuousLinearMap.id ℂ E := by
  have hstar (a : E →L[ℂ] E) (ha : a ∈ S) : Commute (star B) a := by
    simpa only [star_star] using commute_star_star.mpr (hB _ (hS a ha))
  obtain ⟨r, hr⟩ := exists_eq_real_smul_of_isSelfAdjoint_of_commute S hirr (realPart B).2
    fun a ha => by
      rw [realPart_apply_coe]
      exact ((hB a ha).add_left (hstar a ha)).smul_left _
  obtain ⟨s, hs⟩ := exists_eq_real_smul_of_isSelfAdjoint_of_commute S hirr (imaginaryPart B).2
    fun a ha => by
      rw [imaginaryPart_apply_coe]
      exact (((hB a ha).sub_left (hstar a ha)).smul_left (2 : ℝ)⁻¹).smul_left _
  refine ⟨(r : ℂ) + Complex.I * (s : ℂ), ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart B, hr, hs, smul_smul, add_smul]

end Langlands.Analysis
