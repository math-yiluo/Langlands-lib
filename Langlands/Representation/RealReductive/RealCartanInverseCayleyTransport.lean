import Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot

/-! # Real roots preserved by an inverse Cayley transform -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

open private lie_sum_compactDirection from Langlands.Representation.RealReductive.RealCartanRootCayley
open private lie_cartan_compactDirection coroot_ne_zero
  from Langlands.Representation.RealReductive.RealCartanInverseCayley
open private trace_compactDirection_neg trace_compactDirection_cartan
  from Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra} {α β : h →ₗ[ℝ] ℂ}

private theorem one_tmul_mem_cartanRootSpace_of_real_eigenvector
    (hreal : ∀ Z : h, (α Z).im = 0) {E : R.lieAlgebra}
    (hE : ∀ Z : h, ⁅(Z : R.lieAlgebra), E⁆ = (α Z).re • E) :
    (1 : ℂ) ⊗ₜ[ℝ] E ∈ R.cartanRootSpace h α := by
  apply (R.mem_cartanRootSpace h).mpr
  intro Z
  have hr : ((α Z).re : ℂ) = α Z := Complex.ext (Complex.ofReal_re _) (by simp [hreal Z])
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hE Z, ← TensorProduct.smul_tmul,
    Complex.real_smul, mul_one, hr, TensorProduct.smul_tmul']
  simp

private theorem eq_zero_of_one_tmul_eq_zero (X : R.lieAlgebra)
    (hX : (1 : ℂ) ⊗ₜ[ℝ] X = 0) : X = 0 := by
  have hr := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hX
  simp only [R.complexLieAlgebraCoefficient_tmul, map_zero] at hr
  change (1 : ℂ).re • X = 0 at hr
  simpa only [Complex.one_re, one_smul] using hr

private theorem real_eigenvector_eq_zero_of_not_cartanRoot (hne : α ≠ 0)
    (hnot : ¬ R.IsCartanRoot h α) (hreal : ∀ Z : h, (α Z).im = 0)
    (X : R.lieAlgebra) (hX : ∀ Z : h, ⁅(Z : R.lieAlgebra), X⁆ = (α Z).re • X) : X = 0 := by
  have hm := one_tmul_mem_cartanRootSpace_of_real_eigenvector hreal hX
  have hb : R.cartanRootSpace h α = ⊥ := by
    by_contra hb
    exact hnot ⟨hne, hb⟩
  rw [hb, Submodule.mem_bot] at hm
  exact eq_zero_of_one_tmul_eq_zero X hm

namespace RealCartanRootTriple

variable (P : R.RealCartanRootTriple h α)

private def inverseCayleyCompactCoordinate (hh : R.IsCartanSubalgebra h) :
    P.inverseCayleyCartan hh →ₗ[ℝ] ℝ :=
  (R.lieAlgebraTraceForm P.compactDirection P.compactDirection)⁻¹ •
    (R.lieAlgebraTraceForm P.compactDirection).comp (P.inverseCayleyCartan hh).incl.toLinearMap

private theorem inverseCayleyCompactCoordinate_apply (hh : R.IsCartanSubalgebra h)
    (X : P.inverseCayleyCartan hh) (Z : h) (r : ℝ)
    (hX : (X : R.lieAlgebra) = (Z : R.lieAlgebra) + r • P.compactDirection) :
    P.inverseCayleyCompactCoordinate hh X = r := by
  let d := R.lieAlgebraTraceForm P.compactDirection P.compactDirection
  change d⁻¹ * R.lieAlgebraTraceForm P.compactDirection (X : R.lieAlgebra) = r
  rw [hX, map_add, trace_compactDirection_cartan P hh Z, zero_add, map_smul, smul_eq_mul]
  change d⁻¹ * (r * d) = r
  rw [← div_eq_inv_mul, mul_comm r]
  exact mul_div_cancel_left₀ r (trace_compactDirection_neg P).ne

/-- Project the inverse Cayley Cartan onto the old real root kernel, viewed
as a subspace of the old Cartan. -/
def inverseCayleyKernelProjection (hh : R.IsCartanSubalgebra h) :
    P.inverseCayleyCartan hh →ₗ[ℝ] h := by
  let L : P.inverseCayleyCartan hh →ₗ[ℝ] R.lieAlgebra :=
    (P.inverseCayleyCartan hh).incl.toLinearMap -
      (P.inverseCayleyCompactCoordinate hh).smulRight P.compactDirection
  refine L.codRestrict h.toSubmodule (fun X => ?_)
  obtain ⟨Z, _, r, hX⟩ := (P.mem_inverseCayleyCartan hh X).mp X.property
  change (X : R.lieAlgebra) - P.inverseCayleyCompactCoordinate hh X • P.compactDirection ∈ h
  rw [P.inverseCayleyCompactCoordinate_apply hh X Z r hX, hX, add_sub_cancel_right]
  exact Z.property

theorem inverseCayleyKernelProjection_apply (hh : R.IsCartanSubalgebra h)
    (X : P.inverseCayleyCartan hh) (Z : h) (r : ℝ)
    (hX : (X : R.lieAlgebra) = (Z : R.lieAlgebra) + r • P.compactDirection) :
    P.inverseCayleyKernelProjection hh X = Z := by
  apply Subtype.ext
  change (X : R.lieAlgebra) - P.inverseCayleyCompactCoordinate hh X • P.compactDirection = _
  rw [P.inverseCayleyCompactCoordinate_apply hh X Z r hX, hX, add_sub_cancel_right]

theorem root_eval_inverseCayleyKernelProjection_re (hh : R.IsCartanSubalgebra h)
    (X : P.inverseCayleyCartan hh) : (α (P.inverseCayleyKernelProjection hh X)).re = 0 := by
  obtain ⟨Z, hZ, r, hX⟩ := (P.mem_inverseCayleyCartan hh X).mp X.property
  rw [P.inverseCayleyKernelProjection_apply hh X Z r hX, hZ]

private theorem lie_compactDirection_dagger_eq_zero {X : R.lieAlgebra}
    (hX : ⁅P.compactDirection, X⁆ = 0) : ⁅P.compactDirection, R.daggerLie X⁆ = 0 := by
  have hd := congrArg R.daggerLie hX
  rwa [R.daggerLie_lie, P.daggerLie_compactDirection, lie_neg, lie_skew, map_zero] at hd

private theorem re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero
    (Q : R.RealCartanRootTriple h β) (hPQ : ⁅P.compactDirection, Q.positive⁆ = 0) :
    (α Q.coroot).re = 0 := by
  have hc : ⁅P.compactDirection, (Q.coroot : R.lieAlgebra)⁆ = 0 := by
    rw [← Q.bracket, leibniz_lie, hPQ, P.lie_compactDirection_dagger_eq_zero hPQ, zero_lie,
      lie_zero, add_zero]
  have hsum : P.positive + R.daggerLie P.positive ≠ 0 := by
    intro he
    have ht := lie_sum_compactDirection P
    rw [he, zero_lie, eq_comm, smul_eq_zero] at ht
    exact coroot_ne_zero P (ht.resolve_left (by norm_num))
  have ht := lie_cartan_compactDirection P Q.coroot
  rw [← lie_skew, hc, neg_zero] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_right hsum

/-- A normalized root triple whose root vectors commute with the compact
direction retains its root vectors and coroot after the inverse Cayley step. -/
def inverseCayleyTransportTriple (hh : R.IsCartanSubalgebra h) (Q : R.RealCartanRootTriple h β)
    (hPQ : ⁅P.compactDirection, Q.positive⁆ = 0) :
    R.RealCartanRootTriple (P.inverseCayleyCartan hh) (β.comp (P.inverseCayleyKernelProjection hh)) where
  positive := Q.positive
  coroot := ⟨Q.coroot, (P.mem_inverseCayleyCartan hh _).mpr
    ⟨Q.coroot, P.re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero Q hPQ, 0, by simp⟩⟩
  positive_bracket := by
    intro X
    obtain ⟨Z, _, r, hX⟩ := (P.mem_inverseCayleyCartan hh X).mp X.property
    rw [LinearMap.comp_apply, P.inverseCayleyKernelProjection_apply hh X Z r hX,
      hX, add_lie, smul_lie, hPQ, smul_zero, add_zero, Q.positive_bracket]
  negative_bracket := by
    intro X
    obtain ⟨Z, _, r, hX⟩ := (P.mem_inverseCayleyCartan hh X).mp X.property
    rw [LinearMap.comp_apply, P.inverseCayleyKernelProjection_apply hh X Z r hX,
      hX, add_lie, smul_lie, P.lie_compactDirection_dagger_eq_zero hPQ, smul_zero, add_zero,
      Q.negative_bracket]
  coroot_value := by
    rw [LinearMap.comp_apply, P.inverseCayleyKernelProjection_apply hh _ Q.coroot 0 (by simp),
      Q.coroot_value]
  bracket := Q.bracket

include P in
/-- A normalized triple with a real-valued weight exhibits a real root. -/
theorem isRealCartanRoot_of_im_eq_zero (hreal : ∀ Z : h, (α Z).im = 0) :
    R.IsRealCartanRoot h α := by
  have hne : α ≠ 0 := by
    intro he
    have hv := P.coroot_value
    have hz := congrArg (fun f : h →ₗ[ℝ] ℂ => f P.coroot) he
    rw [LinearMap.zero_apply] at hz
    rw [hz, Complex.zero_re] at hv
    norm_num at hv
  have hp : P.positive ≠ 0 := by
    intro he
    have hb := P.bracket
    rw [he, zero_lie] at hb
    exact coroot_ne_zero P hb.symm
  have hm := one_tmul_mem_cartanRootSpace_of_real_eigenvector hreal P.positive_bracket
  refine ⟨⟨hne, (Submodule.ne_bot_iff _).mpr ⟨_, hm, ?_⟩⟩, hreal⟩
  exact fun he => hp (eq_zero_of_one_tmul_eq_zero P.positive he)

/-- Strongly orthogonal real roots have commuting root vectors. In
particular the compact direction of the first commutes with the positive
root vector of the second, so it admits inverse Cayley transport. -/
theorem lie_compactDirection_positive_eq_zero_of_strong_orthogonality
    (Q : R.RealCartanRootTriple h β) (hα : R.IsRealCartanRoot h α) (hβ : R.IsRealCartanRoot h β)
    (hadd : α + β ≠ 0) (hsub : α - β ≠ 0)
    (hnadd : ¬ R.IsCartanRoot h (α + β)) (hnsub : ¬ R.IsCartanRoot h (α - β)) :
    ⁅P.compactDirection, Q.positive⁆ = 0 := by
  have he : ⁅P.positive, Q.positive⁆ = 0 := by
    refine real_eigenvector_eq_zero_of_not_cartanRoot hadd hnadd (fun Z => ?_) _ (fun Z => ?_)
    · simp [hα.2 Z, hβ.2 Z]
    · rw [leibniz_lie, P.positive_bracket, Q.positive_bracket,
        smul_lie, lie_smul, LinearMap.add_apply, Complex.add_re, add_smul]
  have hf : ⁅P.positive, R.daggerLie Q.positive⁆ = 0 := by
    refine real_eigenvector_eq_zero_of_not_cartanRoot hsub hnsub (fun Z => ?_) _ (fun Z => ?_)
    · simp [hα.2 Z, hβ.2 Z]
    · rw [leibniz_lie, P.positive_bracket, Q.negative_bracket,
        smul_lie, lie_smul, LinearMap.sub_apply, Complex.sub_re, sub_smul, neg_smul, sub_eq_add_neg]
  have hfe := congrArg R.daggerLie hf
  rw [R.daggerLie_lie, R.daggerLie_daggerLie, map_zero] at hfe
  rw [compactDirection, sub_lie, he, ← lie_skew, hfe, neg_zero, sub_zero]

end RealCartanRootTriple

end Langlands.RealReductive.RealReductiveGroup
