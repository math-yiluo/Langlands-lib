import Langlands.Stabilization.Global.SimpleInfinity

/-! # Extension of invariant joint Paley–Wiener families -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.Archimedean.PW

namespace Langlands.Stabilization.Global
open SimpleSpectrum

universe i j x y r s

theorem simpleInfinity : SimpleInfinityStatement.{i, j, x, y, r, s} := by
  classical
  intro I J P ι C
  suffices extend : ∀ (g : (induced P ι).Family) (r : Radius) (s : Finset J),
      Invariant (induced P ι) C.target g → (induced P ι).Full r g →
      Supported (induced P ι) s g → ∃ f : P.Family,
        Invariant P C.source f ∧ P.Full r f ∧ (∃ t, Supported P t f) ∧
        (∀ a, f (ι a) = g a) ∧ ∀ b ∉ Set.range ι, f b = 0 by
    refine ⟨extend, ?_⟩
    intro X Y R S _ _ _ _ _ _ B M y
    obtain ⟨r, hr⟩ := M.estimate y
    obtain ⟨s, hs⟩ := M.finite y
    obtain ⟨f, hi, hf, ht, hmatch, _⟩ := extend _ r s (M.invariant y) hr hs
    obtain ⟨x, hx⟩ := M.realize f hi ⟨r, hf⟩ ht
    have he : M.transfer x = M.stable y := by
      apply M.separates
      funext a
      rw [M.spectral, hx, hmatch]
    exact ⟨x, (M.source_rows x).trans ((congrArg M.rows he).trans (M.target_rows y).symm)⟩
  intro g r s hinv hfull hs
  have slice : ∀ i, ∃ u : Parameter (P.dim i) → ℂ,
      (∀ a z w, point P ι ⟨a,z⟩ = ⟨i,w⟩ → g a z = u w) ∧
      (i ∉ Set.range ι → u = 0) := by
    intro i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨b, rfl⟩ := hi
      refine ⟨g b, ?_, fun h => (h ⟨b, rfl⟩).elim⟩
      intro a z w hw
      apply hinv ⟨a,z⟩ ⟨b,w⟩
      apply C.reflects
      rw [hw]
      exact C.source.refl _
    · refine ⟨0, ?_, fun _ => rfl⟩
      intro a z w hw
      exact (hi ⟨a, congrArg Sigma.fst hw⟩).elim
  choose f hf hz using slice
  have hmatch : ∀ a, f (ι a) = g a :=
    fun a => funext fun z => (hf (ι a) a z z rfl).symm
  refine ⟨f, ?_, ⟨?_, ?_⟩, ⟨s.image ι, ?_⟩, hmatch, hz⟩
  · rintro ⟨i,z⟩ ⟨j,w⟩ he
    change f i z = f j w
    by_cases hi : i ∈ Set.range ι
    · have hj : j ∈ Set.range ι := C.saturated _ _ he hi
      obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [hmatch, hmatch]
      exact hinv ⟨a,z⟩ ⟨b,w⟩ (C.reflects _ _ he)
    · have hj : j ∉ Set.range ι := fun h => hi (C.saturated _ _ (C.source.symm he) h)
      rw [hz i hi, hz j hj]
      rfl
  · intro i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      rw [hmatch]
      exact hfull.1 a
    · rw [hz i hi]
      exact differentiable_const _
  · intro N
    obtain ⟨K, hK, hbound⟩ := hfull.2 N
    refine ⟨K, hK, ?_⟩
    intro i w
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      rw [hmatch]
      exact hbound a w
    · simpa only [hz i hi, Pi.zero_apply, norm_zero, mul_zero] using hK
  · intro i hi
    by_cases h : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := h
      exact (hmatch a).trans (hs a (fun ha => hi (Finset.mem_image_of_mem ι ha)))
    · exact hz i h

end Langlands.Stabilization.Global
