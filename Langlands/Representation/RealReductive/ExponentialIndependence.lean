import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Independence of exponentials on a real interval -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Langlands

private def exponentialCharacter (a : ℂ) : Multiplicative ℂ →* ℂ where
  toFun z := Complex.exp (Multiplicative.toAdd z * a)
  map_one' := by simp
  map_mul' z w := by simp [add_mul, Complex.exp_add]

private theorem exponentialCharacter_injective : Function.Injective exponentialCharacter := by
  intro a b h
  have he : (fun z : ℂ => Complex.exp (z * a)) = fun z : ℂ => Complex.exp (z * b) :=
    funext fun z => DFunLike.congr_fun h (Multiplicative.ofAdd z)
  have hderiv (a : ℂ) : HasDerivAt (fun z : ℂ => Complex.exp (z * a)) a 0 := by
    simpa only [Function.comp_def, id_eq, zero_mul, Complex.exp_zero, one_mul] using
      (Complex.hasDerivAt_exp ((0 : ℂ) * a)).comp 0
      ((hasDerivAt_id (0 : ℂ)).mul_const a)
  exact (hderiv a).unique (he.symm ▸ hderiv b)

open scoped Classical in
/-- In a finite sum of exponentials vanishing at all sufficiently small nonzero real times,
the coefficient sum at each frequency is zero. -/
theorem sum_filter_eq_zero_of_eventually_exp_sum_eq_zero {ι : Type*} [Fintype ι]
    (a c : ι → ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑ i, c i * Complex.exp ((t : ℂ) * a i) = 0)
    (b : ℂ) :
    ∑ i ∈ Finset.univ.filter (fun i => a i = b), c i = 0 := by
  let F (z : ℂ) := ∑ i, c i * Complex.exp (z * a i)
  have hF : AnalyticOnNhd ℂ F Set.univ := by
    apply Finset.analyticOnNhd_fun_sum
    intro i _
    exact analyticOnNhd_const.mul ((analyticOnNhd_cexp (u := Set.univ)).comp
      (analyticOnNhd_id.mul analyticOnNhd_const) (Set.mapsTo_univ _ _))
  have htendsto : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
      simpa using ht
  have hf : F = fun _ => 0 := by
    apply hF.eq_of_frequently_eq analyticOnNhd_const
    exact htendsto.frequently (show ∃ᶠ t : ℝ in 𝓝[≠] 0, F (t : ℂ) = 0 from h.frequently)
  let s := Finset.univ.image a
  let C (x : ℂ) := ∑ i ∈ Finset.univ.filter (fun i => a i = x), c i
  have hlinear : LinearIndependent ℂ
      (fun x : ℂ => (exponentialCharacter x : Multiplicative ℂ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp _ exponentialCharacter_injective
  have hsum : ∑ x ∈ s, C x • (exponentialCharacter x : Multiplicative ℂ → ℂ) = 0 := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← congrFun hf (Multiplicative.toAdd z)]
    dsimp only [F, C]
    calc
      _ = ∑ x ∈ s, ∑ i ∈ Finset.univ.filter (fun i => a i = x),
          c i * Complex.exp (Multiplicative.toAdd z * a i) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
        rfl
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem a hi) _
  by_cases hb : b ∈ s
  · exact linearIndependent_iff'.mp hlinear s C hsum b hb
  · apply Finset.sum_eq_zero
    intro i hi
    exact (hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)).elim

end Langlands
