import Langlands.Global.Factors.CuspidalPairPoleStatement
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # Meromorphy from a two-point pole profile -/

namespace Langlands.Global.CuspidalPairPoles

/-- The two-point pole profile gives global meromorphy. -/
theorem HasSimplePoleProfile.meromorphic {Λ : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) : Meromorphic Λ := by
  intro s
  by_cases hs : s ∈ ({0, 1} : Set ℂ)
  · exact (hΛ.2 s hs).1
  · have hU : IsOpen ({0, 1} : Set ℂ)ᶜ :=
      ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
    exact (hΛ.1.analyticAt (hU.mem_nhds hs)).meromorphicAt

end Langlands.Global.CuspidalPairPoles
