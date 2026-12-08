import Langlands.Analysis.CoordinateScalarDifferentialOperator
import Mathlib.Analysis.Distribution.TestFunction

/-! # Test actions of coordinate scalar differential operators -/

noncomputable section

open Function Set Filter
open scoped ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.Analysis.CoordinateScalarOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d r : ℕ}
  (D : CoordinateScalarOperator E d r)

/-- The pointwise action only depends on the germ of the input. -/
theorem action_congr_of_eventuallyEq {u v : E → ℂ} {x : E} (h : u =ᶠ[𝓝 x] v) :
    D.action u x = D.action v x := by
  have hderiv (k : ℕ) : iteratedFDeriv ℝ k u x = iteratedFDeriv ℝ k v x :=
    (h.iteratedFDeriv ℝ k).eq_of_nhds
  simp only [action, hderiv]

/-- A coordinate operator cannot enlarge the topological support of its input. -/
theorem tsupport_action_subset (u : E → ℂ) : tsupport (D.action u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  have hz (k : ℕ) : iteratedFDeriv ℝ k u x = 0 :=
    notMem_support.mp fun h ↦ hn (support_iteratedFDeriv_subset k h)
  apply hx
  simp [action, hz]

variable {Ω : TopologicalSpace.Opens E}

/-- An operator with coefficients smooth on an open test domain maps its tests to tests. -/
def testAction
    (hD : ∀ k w, ContDiffOn ℝ ∞ (D.coefficient k w) Ω) (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) := by
  have hsupport := D.tsupport_action_subset f
  refine ⟨D.action f, contDiff_iff_contDiffAt.mpr ?_,
    f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsupport,
    hsupport.trans f.tsupport_subset⟩
  intro x
  by_cases hx : x ∈ Ω
  · unfold action
    apply ContDiffAt.sum
    intro k _
    apply ContDiffAt.sum
    intro w _
    refine ((hD k w).contDiffAt (Ω.isOpen.mem_nhds hx)).mul ?_
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k.val ↦ E) ℂ
      (D.basis ∘ w)).contDiff.comp (f.contDiff.iteratedFDeriv_right (by simp))).contDiffAt
  · have hx' : x ∈ (tsupport f)ᶜ := fun h ↦ hx (f.tsupport_subset h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx'] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hsupport h))

@[simp]
theorem testAction_apply (hD : ∀ k w, ContDiffOn ℝ ∞ (D.coefficient k w) Ω)
    (f : 𝓓(Ω, ℂ)) (x : E) : D.testAction hD f x = D.action f x := rfl

end Langlands.Analysis.CoordinateScalarOperator
