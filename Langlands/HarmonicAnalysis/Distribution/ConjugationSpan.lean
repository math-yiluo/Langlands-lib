import Langlands.HarmonicAnalysis.Distribution.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The span of conjugation differences and its annihilator -/

namespace Langlands.HarmonicAnalysis.Distribution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The pointwise span of the differences between selected tests and their conjugates. -/
def conjugationDifferenceSpan (P : SchwartzBruhat G → Prop) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {φ | ∃ (h : SchwartzBruhat G) (y : G),
    P h ∧ φ = fun x => h x - h (y⁻¹ * x * y)}

/-- The pointwise span of conjugation differences of the selected test functions is detected
by algebraic distributions that are invariant on those tests. -/
theorem mem_conjugationDifferenceSpan_iff (P : SchwartzBruhat G → Prop)
    (f : SchwartzBruhat G) :
    (f : G → ℂ) ∈ conjugationDifferenceSpan P ↔
      ∀ T : Distribution G,
        (∀ (h : SchwartzBruhat G) (y : G), P h →
          T (Hecke.TestFunction.pullback (conjugationHomeomorph y⁻¹) h) = T h) →
        T f = 0 := by
  let j : SchwartzBruhat G →ₗ[ℂ] G → ℂ := (schwartzBruhatSubmodule G).subtype
  let S : Set (SchwartzBruhat G) := {φ | ∃ (h : SchwartzBruhat G) (y : G),
    P h ∧ φ = h - Hecke.TestFunction.pullback (conjugationHomeomorph y⁻¹) h}
  have hImage : j '' S = {φ : G → ℂ | ∃ (h : SchwartzBruhat G) (y : G),
      P h ∧ φ = fun x => h x - h (y⁻¹ * x * y)} := by
    ext φ
    constructor
    · rintro ⟨_, ⟨h, y, hh, rfl⟩, rfl⟩
      refine ⟨h, y, hh, funext fun x => ?_⟩
      change h x - h (y⁻¹ * x * y⁻¹⁻¹) = _
      rw [inv_inv]
    · rintro ⟨h, y, hh, rfl⟩
      refine ⟨_, ⟨h, y, hh, rfl⟩, funext fun x => ?_⟩
      change h x - h (y⁻¹ * x * y⁻¹⁻¹) = _
      rw [inv_inv]
  change j f ∈ Submodule.span ℂ _ ↔ _
  rw [← hImage, ← Submodule.map_span]
  have hmem : j f ∈ (Submodule.span ℂ S).map j ↔ f ∈ Submodule.span ℂ S := by
    constructor
    · rintro ⟨g, hg, he⟩
      exact (Subtype.ext he : g = f) ▸ hg
    · intro hf
      exact ⟨f, hf, rfl⟩
  rw [hmem, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  have hann (T : Distribution G) : T ∈ (Submodule.span ℂ S).dualAnnihilator ↔
      ∀ (h : SchwartzBruhat G) (y : G), P h →
        T (Hecke.TestFunction.pullback (conjugationHomeomorph y⁻¹) h) = T h := by
    constructor
    · intro hT h y hh
      have hz := (Submodule.mem_dualAnnihilator T).mp hT _
        (Submodule.subset_span (⟨h, y, hh, rfl⟩ : _ ∈ S))
      rw [map_sub, sub_eq_zero] at hz
      exact hz.symm
    · intro hT
      rw [Submodule.mem_dualAnnihilator]
      have hker : Submodule.span ℂ S ≤ LinearMap.ker T := by
        apply Submodule.span_le.mpr
        rintro _ ⟨h, y, hh, rfl⟩
        apply LinearMap.mem_ker.mpr
        rw [map_sub, hT h y hh, sub_self]
      exact fun g hg => LinearMap.mem_ker.mp (hker hg)
  simp only [hann]

end Langlands.HarmonicAnalysis.Distribution
