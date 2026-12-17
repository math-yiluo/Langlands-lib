import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

/-! # Local coefficients on a parameter line -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped Topology

/-- The direction of the local coefficient equation on a test section.
In the exceptional orthogonal case the source value includes left translation. -/
def LocalCoefficientAt (C source targetAfterJ : ℂ) : Prop := C * targetAfterJ = source

/-- Equality off the centre of a germ, allowing both zeros and poles there. -/
def LocalCoefficientGerm (C source targetAfterJ : ℂ → ℂ) (s : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] s, LocalCoefficientAt (C z) (source z) (targetAfterJ z)

variable {C D A B E r R : ℂ → ℂ} {s t : ℂ}

/-- One test with nonzero source germ suffices for uniqueness, given eventual
nonvanishing of its values. -/
theorem LocalCoefficientGerm.unique (h : LocalCoefficientGerm C A B s)
    (h' : LocalCoefficientGerm D A B s) (ha : ∀ᶠ z in 𝓝[≠] s, A z ≠ 0) :
    C =ᶠ[𝓝[≠] s] D := by
  filter_upwards [h, h', ha] with z hz hz' hne
  change C z * B z = A z at hz
  change D z * B z = A z at hz'
  exact mul_right_cancel₀ (right_ne_zero_of_mul (hz.symm ▸ hne)) (hz.trans hz'.symm)

/-- Compose equations evaluated on the original and intermediate sections. -/
theorem LocalCoefficientGerm.trans (h : LocalCoefficientGerm C A B s)
    (h' : LocalCoefficientGerm D B E s) : LocalCoefficientGerm (C * D) A E s := by
  filter_upwards [h, h'] with z hz hz'
  exact (mul_assoc (C z) (D z) (E z)).trans ((congrArg (C z * ·) hz').trans hz)

/-- Continue the equation from one germ throughout a connected region. The
hypotheses are on the three evaluated functions separately. -/
theorem LocalCoefficientGerm.continueOn (h : LocalCoefficientGerm C A B s)
    {U : Set ℂ} (hU : IsPreconnected U) (hs : s ∈ U) (ht : t ∈ U)
    (hc : MeromorphicOn C U) (ha : MeromorphicOn A U) (hb : MeromorphicOn B U) :
    LocalCoefficientGerm C A B t := by
  have hd : MeromorphicOn (C * B - A) U := (hc.mul hb).sub ha
  have hz : meromorphicOrderAt (C * B - A) s = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [h] with z he
    exact sub_eq_zero.mpr he
  have hzt := hd.meromorphicOrderAt_eq_top_of_isPreconnected hU hs ht hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hzt] with z he
  exact sub_eq_zero.mp he

/-- If the unnormalized evaluation is `r` times the normalized one, only the
product `C * r` has to have a limit. Neither factor is evaluated at the centre. -/
theorem LocalCoefficientGerm.specialize (h : LocalCoefficientGerm C A B s)
    (hr : B =ᶠ[𝓝[≠] s] r * R) {c a b : ℂ}
    (hp : Tendsto (C * r) (𝓝[≠] s) (𝓝 c))
    (ha : Tendsto A (𝓝[≠] s) (𝓝 a)) (hb : Tendsto R (𝓝[≠] s) (𝓝 b)) :
    c * b = a := by
  apply tendsto_nhds_unique_of_eventuallyEq (hp.mul hb) ha
  filter_upwards [h, hr] with z hz he
  exact (mul_assoc (C z) (r z) (R z)).trans ((congrArg (C z * ·) he.symm).trans hz)

/-- Specialization at a regular point of the normalized evaluation. -/
theorem LocalCoefficientGerm.specialize_one (h : LocalCoefficientGerm C A B s)
    (hr : B =ᶠ[𝓝[≠] s] r * R) (hp : Tendsto (C * r) (𝓝[≠] s) (𝓝 1))
    (ha : ContinuousAt A s) (hb : ContinuousAt R s) : R s = A s := by
  simpa only [one_mul] using h.specialize hr hp ha.continuousWithinAt hb.continuousWithinAt

end Langlands.Endoscopy.GenericIntertwining
