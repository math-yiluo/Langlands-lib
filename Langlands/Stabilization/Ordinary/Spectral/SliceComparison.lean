import Langlands.Stabilization.Ordinary.Spectral.SliceRegrouping
import Langlands.Stabilization.Ordinary.Spectral.DiscreteComparison

/-! From the individual comparisons to the discrete identities at a radius. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers DiscreteCoverage

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A)

/-- Compatibility of the parameter radii with the canonical characters on
the support and the shift on each proper link. -/
structure Radii where
  height : ∀ i, P.Ω i → ℝ
  onSupport : ∀ i t (π : (A.site i).data.Support t), height i (label (P.coord i) π) = t
  translate : ∀ i c t, 0 ≤ t → ∀ ν, height (A.next i c) ν = t + (A.link i c).shift →
    height i (P.push i c ν) = t

/-- The comparison at one infinitesimal parameter on a finite-place test. -/
def differenceSliceAt (i : ι) (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests)
    (ν : P.Ω i) : ℂ :=
  P.endoscopicSlice i id ν t (extend M f) - P.traceSlice i id ν t (extend M f)

/-- The quasisplit subtraction at one infinitesimal parameter. -/
def stableSliceAt (i : ι) (_hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests) (ν : P.Ω i) : ℂ :=
  P.residualSlice i id ν t (extend M f)

theorem differenceSliceAt_eq (i : ι) (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests)
    (ν : P.Ω i) (hf : M.Estimated t f) :
    P.differenceSliceAt i t M f ν =
      P.endoscopicSlice i id ν t (extend M f) - slice (P.coord i) M t f ν := by
  unfold differenceSliceAt
  exact congrArg (_ - ·) (ordinarySlice_extend (A.site i).level ((A.site i).estimated t)
    (P.coord i) ν M f hf)

namespace Radii

variable {P} (R : P.Radii)

include R in
theorem trace_zero (i : ι) (t : ℝ) (ν : P.Ω i) (hν : R.height i ν ≠ t) :
    P.traceSlice i id ν t = 0 := by
  refine ordinarySlice_eq_zero (A.site i).level ((A.site i).estimated t) (P.coord i) ν ?_
  intro π hπ
  exact hν (hπ ▸ R.onSupport i t π)

/-- The rank induction uses the translation law only over the radius in question. -/
theorem residual_zero (i : ι) (t : ℝ) (ht : 0 ≤ t) (ν : P.Ω i) (hν : R.height i ν ≠ t) :
    P.residualSlice i id ν t = 0 := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    rw [P.residualSlice_eq, R.trace_zero i t ν hν]
    have hz : P.auxiliarySlice i id ν t = 0 := by
      funext c
      apply LinearMap.ext
      intro x
      refine (P.auxiliarySlice_hasSum i id ν t c x).unique ?_
      refine hasSum_zero.congr_fun fun μ => ?_
      have hm : R.height (A.next i c) μ.val ≠ t + (A.link i c).shift := by
        intro he
        exact hν ((congrArg (R.height i) μ.property.symm).trans (R.translate i c t ht μ.val he))
      rw [ih (A.next i c) (A.decrease i c) _ (add_nonneg ht (A.link i c).shift.coe_nonneg) μ.val hm]
      rfl
    change 0 - A.combine i (P.auxiliarySlice i id ν t) = 0
    rw [hz]
    apply LinearMap.ext
    intro x
    simp [combine_apply, term]

/-- The first sum after (9.1)–(9.2), restricted to the indicated radius. -/
theorem hasSum_difference (i : ι) (t : ℝ) (ht : 0 ≤ t) (M : (A.site i).data.Level) (f : M.Tests) :
    HasSum (fun ν : {ν // R.height i ν = t} => P.differenceSliceAt i t M f ν.val)
      (A.differenceAt i t M f) := by
  have hs : Function.support (P.differenceSliceAt i t M f) ⊆ {ν | R.height i ν = t} := by
    intro ν hν
    by_contra hn
    apply hν
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · rw [differenceSliceAt, P.endoscopicSlice_quasi i hq, sub_self]
    · have hz := R.residual_zero i t ht ν hn
      rw [P.residualSlice_eq, R.trace_zero i t ν hn, zero_sub, neg_eq_zero] at hz
      rw [differenceSliceAt, endoscopicSlice, ite_eq_right hq, hz, R.trace_zero i t ν hn,
        add_zero, sub_self]
  exact (hasSum_subtype_iff_of_support_subset hs).mpr
    ((P.hasSum_endoscopicSlice i id t (extend M f)).sub (P.hasSum_traceSlice i id t (extend M f)))

/-- The second sum, for a quasisplit source, before imposing instability on the test. -/
theorem hasSum_stable (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ht : 0 ≤ t) (M : (A.site i).data.Level) (f : M.Tests) :
    HasSum (fun ν : {ν // R.height i ν = t} => P.stableSliceAt i hq t M f ν.val)
      (A.stableAt i hq t M f) := by
  have hs : Function.support (P.stableSliceAt i hq t M f) ⊆ {ν | R.height i ν = t} := by
    intro ν hν
    by_contra hn
    exact hν (by rw [stableSliceAt, R.residual_zero i t ht ν hn]; rfl)
  exact (hasSum_subtype_iff_of_support_subset hs).mpr (P.hasSum_residualSlice i id t (extend M f))

theorem difference_eq_zero (i : ι) (t : ℝ) (ht : 0 ≤ t) (M : (A.site i).data.Level) (f : M.Tests)
    (h : ∀ ν, R.height i ν = t → P.differenceSliceAt i t M f ν = 0) :
    A.differenceAt i t M f = 0 :=
  (R.hasSum_difference i t ht M f).unique (hasSum_zero.congr_fun fun ν => h ν.val ν.property)

theorem stable_eq_zero (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ht : 0 ≤ t) (M : (A.site i).data.Level) (f : M.Tests)
    (h : ∀ ν, R.height i ν = t → P.stableSliceAt i hq t M f ν = 0) :
    A.stableAt i hq t M f = 0 :=
  (R.hasSum_stable i hq t ht M f).unique (hasSum_zero.congr_fun fun ν => h ν.val ν.property)

/-- Apply the quasisplit comparisons only on the prescribed null target tensors. -/
theorem lowerNull_of_comparison (i : ι) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ c j g, (A.link i c).levels.Null j g → ∀ ν,
      R.height (A.next i c) ν = t + (A.link i c).shift →
      P.stableSliceAt (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift)
        ((A.link i c).levels.targetLevel j) (((A.link i c).levels.target j).atLevel g) ν = 0) :
    A.LowerNull i t := by
  refine (A.lowerNull_iff i t).mpr fun c j g hg => ?_
  exact R.stable_eq_zero _ _ _ (add_nonneg ht (A.link i c).shift.coe_nonneg) _ _ (h c j g hg)

/-- The weighted adelic identity follows by testing the individual differences
on all refinements above any fixed finite set. -/
theorem weighted_of_comparison (i : ι)
    (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
    (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)
    (t : ℝ) (ht : 0 ≤ t) (W : Finset (Place F))
    (h : ∀ M, Refines (A.site i).level M → W ⊆ M.V → ∀ f ν,
      R.height i ν = t → P.differenceSliceAt i t M f ν = 0) (x : (A.site i).Test) :
    HasSum (fun c => ((A.site i).S.iota c : ℂ) * A.evaluation i t x c)
      ((A.site i).ordinary t x) := by
  refine (A.weighted_iff_levels i hp hi t W).mpr ?_ x
  exact fun M r hw f => R.difference_eq_zero i t ht M f (h M r hw f)

end Radii
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
