import Langlands.Stabilization.Ordinary.Spectral.LatticeSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Compact height factors in split fibre coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

open MeasureTheory
open scoped ContDiff SchwartzMap

namespace Langlands.Stabilization.Ordinary.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_marginal {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsLocallyFiniteMeasure μ]
    {f : E × K → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x => ∫ z, f (x, z) ∂μ) ∧
      HasCompactSupport (fun x => ∫ z, f (x, z) ∂μ) := by
  constructor
  · let g (x : E) (z : K) := f (x, -z)
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      hf.comp (contDiff_fst.prodMk contDiff_snd.neg)
    have hs : IsCompact ((fun p : E × K => -p.2) '' tsupport f) :=
      hc.isCompact.image continuous_snd.neg
    have hz : ∀ x z, x ∈ Set.univ → z ∉ (fun p : E × K => -p.2) '' tsupport f →
        g x z = 0 := by
      intro x z _ hn
      by_contra h
      exact hn ⟨(x, -z), subset_tsupport f h, neg_neg z⟩
    have h := contDiffOn_convolution_right_with_param_comp (n := ⊤)
      (ContinuousLinearMap.mul ℝ ℂ) (v := fun _ : E => (0 : K))
      contDiffOn_const isOpen_univ hs hz (locallyIntegrable_const (μ := μ) (1 : ℂ))
      hg.contDiffOn
    simpa only [convolution_def, g, zero_sub, neg_neg, ContinuousLinearMap.mul_apply',
      one_mul, contDiffOn_univ] using h
  · apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
    intro x hx
    by_contra hn
    have he (z : K) : f (x, z) = 0 := by
      by_contra h
      exact hn ⟨(x, z), subset_tsupport f h, rfl⟩
    exact hx (by simp [he])

/-- The compact factors away from a distinguished finite place. `K` is the
continuous kernel in a choice of splitting; `J` indexes the other discrete
coordinates, whose total height is `p`. -/
structure HeightFibre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Type
  [normed : NormedAddCommGroup K]
  [space : NormedSpace ℝ K]
  [measurable : MeasurableSpace K]
  [borel : BorelSpace K]
  μ : Measure K
  [localFinite : IsLocallyFiniteMeasure μ]
  f : E × K → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  J : Type
  p : J → E
  c : J → ℂ
  finite : (Function.support c).Finite

attribute [instance] HeightFibre.normed HeightFibre.space HeightFibre.measurable
  HeightFibre.borel HeightFibre.localFinite

namespace HeightFibre

variable (A : HeightFibre E)

def profile (x : E) : ℂ := ∑' j, A.c j * ∫ z, A.f (x - A.p j, z) ∂A.μ

theorem regular : ContDiff ℝ ∞ A.profile ∧ HasCompactSupport A.profile := by
  classical
  let h (x : E) := ∫ z, A.f (x, z) ∂A.μ
  obtain ⟨hs, hc⟩ := compact_marginal A.μ A.smooth A.compact
  have he : A.profile = fun x => ∑ j ∈ A.finite.toFinset, A.c j * h (x - A.p j) := by
    funext x
    apply tsum_eq_sum
    intro j hj
    have hz : A.c j = 0 := by simpa only [Set.Finite.mem_toFinset, Function.mem_support,
      not_not] using hj
    rw [hz, zero_mul]
  rw [he]
  constructor
  · exact ContDiff.sum fun j _ => contDiff_const.mul (hs.comp (contDiff_id.sub contDiff_const))
  · have hi (j : A.J) (_ : j ∈ A.finite.toFinset) :
        HasCompactSupport (fun x => A.c j * h (x - A.p j)) := by
      simp only [sub_eq_add_neg]
      exact (hc.comp_homeomorph (Homeomorph.addRight (-(A.p j)))).mul_left
    convert HasCompactSupport.finset_sum (f := fun j x => A.c j * h (x - A.p j)) hi using 1
    funext x
    rw [Finset.sum_apply]

def schwartz : 𝓢(E, ℂ) := A.regular.2.toSchwartzMap A.regular.1

theorem schwartz_apply (x : E) : A.schwartz x = A.profile x := rfl

theorem exceptional {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {L : Submodule ℤ U} [DiscreteTopology L]
    {b : L → ℂ} (hb : Rapid b) (P : U →L[ℝ] E) :
    ∃ h : 𝓢(E, ℂ), ∀ x, h x = ∑' z : L, b z * A.profile (x - P z) :=
  hb.smooth P A.schwartz

end HeightFibre

end Langlands.Stabilization.Ordinary.Spectral
