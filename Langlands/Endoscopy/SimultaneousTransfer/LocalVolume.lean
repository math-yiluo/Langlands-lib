import Langlands.Endoscopy.SimultaneousTransfer.TransitionAlignment

/-! # Comparing local volume normalizations in a commutative square -/
noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z
set_option autoImplicit false

variable {A : Type u} {B : Type v} {D : Type w} {C : Type z}
  [Group A] [Group B] [Group D] [Group C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace C]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] [MeasurableSpace C]

/-- Preservation of compact volumes near the identity. -/
def LocalVolume (f : A →* B) (m : Measure A) (n : Measure B) : Prop :=
  ∃ U : Set A, IsOpen U ∧ 1 ∈ U ∧ ∀ K : Set A, IsCompact K → K ⊆ U → m K = n (f '' K)

namespace LocalVolume

variable {f : A →* B} {g : D →* C} {m : Measure A} {n : Measure B} {r : Measure D} {s : Measure C}

theorem of_restrict [T2Space B] [BorelSpace B] {U : Set A} (hf : Continuous f)
    (ho : IsOpen U) (hu : 1 ∈ U) (hi : Set.InjOn f U)
    (hp : MeasurePreserving f (m.restrict U) (n.restrict (f '' U))) : LocalVolume f m n := by
  refine ⟨U, ho, hu, fun K hk hku => ?_⟩
  have hmeas := (hk.image hf).measurableSet
  have h := Measure.map_apply (μ := m.restrict U) hp.measurable hmeas
  have hpre : f ⁻¹' (f '' K) ∩ U = K := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, e⟩, hx⟩
      exact hi (hku hy) hx e ▸ hy
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hku hx⟩
  rw [hp.map_eq, Measure.restrict_apply hmeas, Set.inter_eq_self_of_subset_left (Set.image_mono hku),
    Measure.restrict_apply (hp.measurable hmeas), hpre] at h
  exact h.symm

/-- The horizontal maps preserve volumes locally. If the target vertical
map preserves measures, the inverse source vertical map has the right
volume on a positive compact. -/
theorem compare [LocallyCompactSpace A] [T2Space C] [BorelSpace C]
    (e : D ≃ₜ* A) (j : B ≃ₜ* C) (hf : LocalVolume f m n) (hg : LocalVolume g r s)
    (cg : Continuous g) (hj : MeasurePreserving j n s)
    (square : ∀ x, j (f (e x)) = g x) : ChartIso.Volume e r m := by
  obtain ⟨U, hu, h1, hU⟩ := hf
  obtain ⟨V, hv, h2, hV⟩ := hg
  obtain ⟨K, hk, hmem, hsub⟩ := exists_compact_subset (hu.inter (hv.preimage e.symm.continuous))
    (show (1 : A) ∈ U ∩ e.symm ⁻¹' V from ⟨h1, by simpa using h2⟩)
  have hke : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.mpr hk
  have hkv : e ⁻¹' K ⊆ V := by
    intro x hx
    simpa using (show e.symm (e x) ∈ V from (hsub hx).2)
  have he : j ⁻¹' (g '' (e ⁻¹' K)) = f '' K := by
    ext y
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨e x, hx, j.injective ((square x).trans hy)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, by simpa using hx, by rw [← square, e.apply_symm_apply]⟩
  refine ⟨⟨⟨K, hk⟩, 1, hmem⟩, ?_⟩
  change r (e ⁻¹' K) = m K
  rw [hV _ hke hkv, hU _ hk (fun _ hx => (hsub hx).1), ← hj.map_eq,
    Measure.map_apply hj.measurable (hke.image cg).measurableSet, he]

end LocalVolume
end Langlands.Endoscopy.SimultaneousTransfer
