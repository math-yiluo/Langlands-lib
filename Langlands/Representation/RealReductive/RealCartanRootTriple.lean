import Langlands.Representation.RealReductive.CartanRegularFactors

/-! # A normalized triple of a real Cartan root -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

open private exists_real_rootVector
  from Langlands.Representation.RealReductive.CartanRegularFactors
open private daggerLie_mem_cartan_of_isThetaStable
  from Langlands.Representation.RealReductive.CartanRootMultiplicity

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}

/-- A normalized real root triple for a Cartan. The negative root vector is
the dagger of the positive root vector. -/
structure RealCartanRootTriple (h : LieSubalgebra ℝ R.lieAlgebra) (α : h →ₗ[ℝ] ℂ) where
  positive : R.lieAlgebra
  coroot : h
  positive_bracket : ∀ Z : h, ⁅(Z : R.lieAlgebra), positive⁆ = (α Z).re • positive
  negative_bracket :
    ∀ Z : h, ⁅(Z : R.lieAlgebra), R.daggerLie positive⁆ = -(α Z).re • R.daggerLie positive
  coroot_value : (α coroot).re = 2
  bracket : ⁅positive, R.daggerLie positive⁆ = (coroot : R.lieAlgebra)

private theorem bracket_of_real_tmul_mem_rootSpace {β : h →ₗ[ℝ] ℂ} {E : R.lieAlgebra}
    (hE : (1 : ℂ) ⊗ₜ[ℝ] E ∈ R.cartanRootSpace h β) (Z : h) :
    ⁅(Z : R.lieAlgebra), E⁆ = (β Z).re • E := by
  have he := (R.mem_cartanRootSpace h).mp hE Z
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one] at he
  have hreal := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
  simp only [R.complexLieAlgebraCoefficient_tmul] at hreal
  change (1 : ℂ).re • ⁅(Z : R.lieAlgebra), E⁆ = (β Z).re • E at hreal
  simpa only [Complex.one_re, one_smul] using hreal

/-- Every real root of a θ-stable Cartan admits a normalized real root triple. -/
theorem nonempty_realCartanRootTriple
    (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α) :
    Nonempty (R.RealCartanRootTriple h α) := by
  obtain ⟨E, hE, hroot⟩ := exists_real_rootVector hα
  let F := R.daggerLie E
  have hEc : (1 : ℂ) ⊗ₜ[ℝ] E ≠ 0 := by
    intro he
    apply hE
    have hreal := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
    simp only [R.complexLieAlgebraCoefficient_tmul, map_zero] at hreal
    change (1 : ℂ).re • E = 0 at hreal
    simpa only [Complex.one_re, one_smul] using hreal
  have hFroot := (R.complexDagger_mem_neg_and_ne_zero
    (fun _ hY => daggerLie_mem_cartan_of_isThetaStable R hh hY) hroot hEc).1
  rw [R.complexDagger_tmul, map_one] at hFroot
  have hplus (Z : h) : ⁅(Z : R.lieAlgebra), E⁆ = (α Z).re • E :=
    R.bracket_of_real_tmul_mem_rootSpace hroot Z
  have hminus (Z : h) : ⁅(Z : R.lieAlgebra), F⁆ = -(α Z).re • F := by
    simpa only [F, LinearMap.neg_apply, Complex.neg_re]
      using R.bracket_of_real_tmul_mem_rootSpace hFroot Z
  let H := ⁅E, F⁆
  have hH : H ∈ h := by
    rw [← hh.1.self_normalizing]
    apply (h.mem_normalizer_iff H).mpr
    intro Z hZ
    have he : ⁅Z, H⁆ = 0 := by
      change ⁅Z, ⁅E, F⁆⁆ = 0
      rw [leibniz_lie, hplus ⟨Z, hZ⟩, hminus ⟨Z, hZ⟩, smul_lie, lie_smul,
        neg_smul, add_neg_cancel]
    rw [← lie_skew, he, neg_zero]
    exact h.zero_mem
  have hHd : R.daggerLie H = H := by
    change R.daggerLie ⁅E, R.daggerLie E⁆ = H
    rw [R.daggerLie_lie, R.daggerLie_daggerLie]
  let H₀ : h := ⟨H, hH⟩
  have htrace (Z : h) :
      R.lieAlgebraTraceForm H Z = (α Z).re * R.lieAlgebraTraceForm E F := by
    change R.lieAlgebraTraceForm ⁅E, F⁆ Z = _
    rw [R.lieAlgebraTraceForm_lie_left, ← lie_skew E (Z : R.lieAlgebra), hplus Z, map_neg,
      neg_neg, map_smul, smul_eq_mul, R.lieAlgebraTraceForm_symmetric F E]
  have hs : 0 < R.lieAlgebraTraceForm E F := R.lieAlgebraTraceForm_daggerLie_pos hE
  have hH₀ : H ≠ 0 := by
    intro he
    apply hα.1.1
    ext1 Z
    apply Complex.ext
    · change (α Z).re = 0
      have hzero := htrace Z
      rw [he, map_zero, LinearMap.zero_apply, zero_eq_mul] at hzero
      exact hzero.resolve_right hs.ne'
    · change (α Z).im = 0
      exact hα.2 Z
  have hpos : 0 < (α H₀).re := by
    have htracepos := R.lieAlgebraTraceForm_daggerLie_pos hH₀
    rw [hHd] at htracepos
    obtain ⟨ha, _⟩ | ⟨_, hb⟩ := mul_pos_iff.mp ((htrace H₀) ▸ htracepos)
    · exact ha
    · exact False.elim (not_lt_of_ge hs.le hb)
  let s := 2 / (α H₀).re
  let c := Real.sqrt s
  have hspos : 0 < s := div_pos (by norm_num) hpos
  have hc : c * c = s := Real.mul_self_sqrt hspos.le
  let E' := c • E
  let H' := s • H₀
  have hFd : R.daggerLie E' = c • F := map_smul R.daggerLie c E
  refine ⟨⟨E', H', fun Z => ?_, fun Z => ?_, ?_, ?_⟩⟩
  · change ⁅(Z : R.lieAlgebra), c • E⁆ = _
    rw [lie_smul, hplus Z, smul_comm]
  · rw [hFd, lie_smul, hminus Z, smul_comm]
  · change (α (s • H₀)).re = 2
    rw [map_smul, Complex.real_smul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, s,
      div_mul_cancel₀ _ hpos.ne']
  · change ⁅c • E, R.daggerLie E'⁆ = s • H
    rw [hFd, smul_lie, lie_smul, smul_smul, hc]

end Langlands.RealReductive.RealReductiveGroup
