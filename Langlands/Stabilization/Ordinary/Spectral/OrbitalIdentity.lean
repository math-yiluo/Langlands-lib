import Langlands.Stabilization.Ordinary.Spectral.OrbitalTransfer

/-! The full elliptic sum on stable classes, conditional on the individual comparisons. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Radii

open DiscreteDomain AdelicDiscrete

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} (R : P.Radii) {i : ι} (t : ℝ) (L : (A.site i).data.Level)

/-- Stable comparison inputs at the proper groups, and also at the source
when the principal class contributes a separate summand. -/
structure StableLevels where
  auxiliary : A.Auxiliary i
  lower : auxiliary.Vanishes R t
  source : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Model L
  principal : ∀ hq, R.Vanishes hq t (source hq)

namespace StableLevels

variable {R t L} (C : R.StableLevels t L) (ht : 0 ≤ t) (f : L.Tests)
  (m : ∀ c, (A.link i c).Matching (extend L f)) {Λ : Type z}

/-- All evaluations use classes in the geometric stable quotients. -/
def value : (A.site i).S.Eell → ℂ :=
  full (fun c => C.lower.value ht c (m c))
    (if hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
      (C.principal hq).distribution ht ((C.source hq).stableClass.rangeRestrict f) else 0)

def sliceValue (p : P.Ω i → Λ) (ω : Λ) : (A.site i).S.Eell → ℂ :=
  full (fun c => C.lower.sliceValue ht c (m c) p ω)
    (if hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
      (C.principal hq).slice ht p ω ((C.source hq).stableClass.rangeRestrict f) else 0)

theorem hasSum_sliceValue (p : P.Ω i → Λ) (d : (A.site i).S.Eell) :
    HasSum (fun ω => C.sliceValue ht f m p ω d) (C.value ht f m d) := by
  by_cases h : ¬ IsSelf (A.site i).S d
  · simp only [value, sliceValue, full, dite_eq_left h]
    exact C.lower.hasSum_sliceValue ht ⟨d, h⟩ (m ⟨d, h⟩) p
  · have hq := (not_not.mp h).1
    simp only [value, sliceValue, full, dite_eq_right h, dite_eq_left hq]
    exact (C.principal hq).hasSum_slice ht p _

/-- Compare each term to the adelic recursion. This uses only stability. -/
theorem value_eq : C.value ht f m = A.evaluation i t (extend L f) := by
  funext d
  by_cases h : ¬ IsSelf (A.site i).S d
  · simp only [value, evaluation, full, dite_eq_left h, C.lower.value_eq]
  · have hq := (not_not.mp h).1
    simp only [value, evaluation, full, dite_eq_right h, dite_eq_left hq, Vanishes.distribution_apply]
    rfl

end StableLevels

variable {R t L} {Λ : Type z} {f : L.Tests}

/-- For a non-quasisplit source, (9.1) implies vanishing of the entire
subtraction at every grouped parameter, including fibres off the radius. -/
theorem residualSlice_vanishes (ht : 0 ≤ t) (hn : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hd : ∀ ν, R.height i ν = t → P.differenceSliceAt i t L f ν = 0)
    (p : P.Ω i → Λ) (ω : Λ) : P.residualSlice i p ω t (extend L f) = 0 := by
  refine (P.residualSlice_fibre i id p ω t (extend L f)).unique ?_
  refine hasSum_zero.congr_fun fun ν => ?_
  by_cases he : R.height i ν.val = t
  · have h := hd ν.val he
    rw [differenceSliceAt, endoscopicSlice, ite_eq_right hn, add_zero, sub_eq_zero] at h
    rw [P.residualSlice_eq, LinearMap.sub_apply, h, sub_self]
  · rw [R.residual_zero i t ht ν.val he]
    rfl

namespace StableLevels

variable (C : R.StableLevels t L) (ht : 0 ≤ t) (f : L.Tests)
  (m : ∀ c, (A.link i c).Matching (extend L f))
  (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
  (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)
  (hd : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ ν, R.height i ν = t → P.differenceSliceAt i t L f ν = 0)

include hp hi hd in
theorem hasSum_traceSlice (p : P.Ω i → Λ) (ω : Λ) :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * C.sliceValue ht f m p ω d)
      (P.traceSlice i p ω t (extend L f)) := by
  have hproper : HasSum (fun c : ProperClass (A.site i).S => ((A.site i).S.iota c.val : ℂ) *
      C.lower.sliceValue ht c (m c) p ω) (P.properSlice i p ω t (extend L f)) := by
    simp only [C.lower.sliceValue_eq]
    exact (A.term_summable i (P.auxiliarySlice i p ω t) (extend L f)).hasSum
  unfold sliceValue
  have hs := weighted_hasSum hp hi _ hproper
    (if hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
      (C.principal hq).slice ht p ω ((C.source hq).stableClass.rangeRestrict f) else 0)
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [ite_eq_left hq] at hs
    rw [dite_eq_left hq, Vanishes.slice_apply, P.residualSlice_eq, LinearMap.sub_apply] at hs ⊢
    rw [add_sub_cancel] at hs
    exact hs
  · have hz := residualSlice_vanishes ht hq (hd hq) p ω
    rw [P.residualSlice_eq, LinearMap.sub_apply, sub_eq_zero] at hz
    rw [ite_eq_right hq, add_zero, ← hz] at hs
    exact hs

include hp hi hd in
theorem hasSum_discreteAt :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * C.value ht f m d)
      (discreteAt (A.site i).data L t f) := by
  rw [C.value_eq]
  have hz : A.differenceAt i t L f = 0 := by
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · exact A.differenceAt_quasi i hq t L f
    · exact R.difference_eq_zero i t ht L f (hd hq)
  rw [differenceAt, sub_eq_zero] at hz
  rw [← hz]
  exact A.endoscopic_hasSum i hp hi t (extend L f)

end StableLevels
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Radii
