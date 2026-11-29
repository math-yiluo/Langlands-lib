import Langlands.JacquetLanglands.LocalCharacter
import Langlands.HarmonicAnalysis.Distribution.OpenRestrictionLocalityProof
import Langlands.HarmonicAnalysis.Distribution.Haar

/-! # Integration on a set with local distribution values -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis

/-- A test supported where a distribution has local values can be integrated against
those values. Only the values on the test support are used. -/
theorem HasLocalValue.integrable_mul_and_eq_integral
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {D : Distribution X} {U : Set X} {θ : X → ℂ}
    (h : ∀ x ∈ U, HasLocalValue μ D x (θ x))
    (f : SchwartzBruhat X) (hf : Function.support f ⊆ U) :
    Integrable (fun x => f x * θ x) μ ∧ D f = ∫ x, f x * θ x ∂μ := by
  classical
  let K := Function.support (f : X → ℂ)
  have hK : IsClopen K := Hecke.TestFunction.isClopen_support f
  let θK (x : X) : ℂ := if x ∈ K then θ x else 0
  have hnear (x : X) (hx : x ∈ K) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        (∀ y ∈ V, θK y = θ x) ∧
        ∀ g : SchwartzBruhat X, Function.support g ⊆ V → D g = θ x * ∫ y, g y ∂μ := by
    obtain ⟨V, hV, hxV, hval⟩ := h x (hf hx)
    refine ⟨V ∩ K, hV.inter hK.isOpen, ⟨hxV, hx⟩, ?_,
      fun g hg => hval g (hg.trans Set.inter_subset_left)⟩
    intro y hy
    rw [show θK y = θ y from ite_eq_left hy.2]
    exact (h y (hf hy.2)).unique ⟨V, hV, hy.1, hval⟩
  have hconst : IsLocallyConstant θK := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨V, hV, hxV, hθ, -⟩ := hnear x hx
      exact Filter.Eventually.mono (hV.mem_nhds hxV)
        fun y hy => (hθ y hy).trans (hθ x hxV).symm
    · exact Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hx)
        fun y hy => (ite_eq_right hy).trans (ite_eq_right hx).symm
  let a : LocallyConstant X ℂ := ⟨θK, hconst⟩
  have heq (x : X) : Distribution.multiplyTest a f x = f x * θ x := by
    rw [Distribution.multiplyTest_apply, mul_comm]
    change f x * θK x = f x * θ x
    by_cases hx : x ∈ K
    · rw [show θK x = θ x from ite_eq_left hx]
    · have hfx : f x = 0 := not_not.mp hx
      simp [hfx]
  refine ⟨(Distribution.test_integrable μ (Distribution.multiplyTest a f)).congr
    (Filter.Eventually.of_forall heq), ?_⟩
  let R : Distribution X := D - Distribution.density μ a
  have hR : R ∈ Distribution.supportedOn Kᶜ := by
    apply Distribution.openRestrictionLocality
    intro x hx
    obtain ⟨V, hV, hxV, hθ, hval⟩ := hnear x (not_not.mp hx)
    refine ⟨V, hV, hxV, ?_⟩
    apply LinearMap.ext
    intro g
    rw [Distribution.restrictOpen_apply, LinearMap.zero_apply]
    let g' := SchwartzBruhat.extendZero hV g
    have hg' : Function.support g' ⊆ V := fun y hy => by
      by_contra hyV
      exact hy (SchwartzBruhat.extendZero_apply_of_not_mem hV g hyV)
    change D g' - Distribution.density μ a g' = 0
    rw [hval g' hg', Distribution.density_apply, ← integral_const_mul]
    apply sub_eq_zero.mpr
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change θ x * g' y = θK y * g' y
    by_cases hy : g' y = 0
    · rw [hy, mul_zero, mul_zero]
    · exact congrArg (· * g' y) (hθ y (hg' hy)).symm
  have hzero : R f = 0 := hR f fun x hx => not_not.mp hx
  have hDf : D f = ∫ x, Distribution.multiplyTest a f x ∂μ := sub_eq_zero.mp hzero
  exact hDf.trans (integral_congr_ae (Filter.Eventually.of_forall heq))

end Langlands.JacquetLanglands
