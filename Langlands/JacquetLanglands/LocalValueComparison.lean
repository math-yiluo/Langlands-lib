import Langlands.JacquetLanglands.LocalCharacter
import Langlands.HarmonicAnalysis.Distribution.Haar

/-!
# Distributions with common local values
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution

universe uX

variable {X : Type uX} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X]

omit [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
/-- Two distributions that agree on the test functions supported in each member of a finite
family of clopen sets agree on every test function supported in the union of the family. -/
theorem eq_of_clopen_cover (Θ₁ Θ₂ : Distribution X) (t : Finset (Set X)) :
    (∀ V ∈ t, IsClopen V ∧
      ∀ h : SchwartzBruhat X, Function.support h ⊆ V → Θ₁ h = Θ₂ h) →
    ∀ g : SchwartzBruhat X, Function.support g ⊆ ⋃ V ∈ t, V → Θ₁ g = Θ₂ g := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro _ g hg
    have hg0 : g = 0 := by
      ext x
      by_contra hx
      have := hg hx
      simp at this
    rw [hg0, map_zero, map_zero]
  | insert V t hV ih =>
    intro ht g hg
    obtain ⟨hVc, hVg⟩ := ht V (Finset.mem_insert_self V t)
    have ht' := fun W hW => ht W (Finset.mem_insert_of_mem hW)
    let g₁ := multiplyTest (LocallyConstant.charFn ℂ hVc) g
    let g₂ := multiplyTest (LocallyConstant.charFn ℂ hVc.compl) g
    have hsplit : g = g₁ + g₂ := by
      ext x
      change g x = (LocallyConstant.charFn ℂ hVc x * g x) +
        (LocallyConstant.charFn ℂ hVc.compl x * g x)
      by_cases hx : x ∈ V
      · simp [LocallyConstant.charFn, hx]
      · simp [LocallyConstant.charFn, hx]
    have h1 : Function.support g₁ ⊆ V := by
      intro x hx
      by_contra hxV
      apply hx
      change LocallyConstant.charFn ℂ hVc x * g x = 0
      simp [LocallyConstant.charFn, hxV]
    have h2 : Function.support g₂ ⊆ ⋃ W ∈ t, W := by
      intro x hx
      have hxV : x ∉ V := by
        intro hxV
        apply hx
        change LocallyConstant.charFn ℂ hVc.compl x * g x = 0
        simp [LocallyConstant.charFn, hxV]
      have hgx : g x ≠ 0 := by
        intro h0
        apply hx
        change LocallyConstant.charFn ℂ hVc.compl x * g x = 0
        rw [h0, mul_zero]
      have hmem := hg hgx
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hmem ⊢
      obtain ⟨W, hW, hxW⟩ := hmem
      rcases hW with rfl | hW
      · exact absurd hxW hxV
      · exact ⟨W, hW, hxW⟩
    rw [hsplit, map_add, map_add, hVg g₁ h1, ih ht' g₂ h2]

variable [MeasurableSpace X]

/-- Two distributions with a common local value at every point of the support of a test
function agree on that test function. -/
theorem eq_of_hasLocalValue_of_support (μ : Measure X) (Θ₁ Θ₂ : Distribution X)
    (f : SchwartzBruhat X)
    (h : ∀ x, f x ≠ 0 → ∃ c, HasLocalValue μ Θ₁ x c ∧ HasLocalValue μ Θ₂ x c) :
    Θ₁ f = Θ₂ f := by
  classical
  have hloc : ∀ x ∈ Function.support f, ∃ V : Set X, IsClopen V ∧ x ∈ V ∧
      ∀ h' : SchwartzBruhat X, Function.support h' ⊆ V → Θ₁ h' = Θ₂ h' := by
    intro x hx
    obtain ⟨c, ⟨U₁, hU₁, hx₁, h₁⟩, ⟨U₂, hU₂, hx₂, h₂⟩⟩ := h x hx
    obtain ⟨V, hV, hxV, hVU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
      ((hU₁.inter hU₂).mem_nhds ⟨hx₁, hx₂⟩)
    exact ⟨V, hV, hxV, fun h' hh' =>
      (h₁ h' (hh'.trans (hVU.trans Set.inter_subset_left))).trans
        (h₂ h' (hh'.trans (hVU.trans Set.inter_subset_right))).symm⟩
  choose! V hV hxV hVgood using hloc
  obtain ⟨s, hs, hcover⟩ := (Hecke.TestFunction.isCompact_support f).elim_nhds_subcover V
    (fun x hx => (hV x hx).isOpen.mem_nhds (hxV x hx))
  refine eq_of_clopen_cover Θ₁ Θ₂ (s.image V) ?_ f ?_
  · intro W hW
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨hV x (hs x hx), hVgood x (hs x hx)⟩
  · intro x hx
    have hmem := hcover hx
    simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨y, hy, hxy⟩ := hmem
    exact ⟨V y, Finset.mem_image_of_mem V hy, hxy⟩

end Langlands.JacquetLanglands
