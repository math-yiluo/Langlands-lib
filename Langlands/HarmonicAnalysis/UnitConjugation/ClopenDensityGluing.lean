import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing

/-! # Gluing regular orbital density on clopen conjugation domains -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Set MeasureTheory
open Langlands.Whittaker
open Langlands.Whittaker.BruhatCompatibleSupport

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- Cutting off by a clopen invariant set preserves regular orbital vanishing. -/
theorem RegularOrbitalVanishing.clopenCutoff {V : Set A} (hV : IsClopen V)
    (hInv : ∀ (u : Aˣ) (X : A), conjugationHomeomorph u X ∈ V ↔ X ∈ V)
    {f : SchwartzBruhat A} (hf : RegularOrbitalVanishing F A f) :
    RegularOrbitalVanishing F A (clopenCutoff hV f) := by
  intro X hX _ _ μG _ μH _ _ ν hν hconv
  rw [orbitalDistribution_apply]
  by_cases hXV : X ∈ V
  · have hEq : orbitalIntegrand X (BruhatCompatibleSupport.clopenCutoff hV f) = orbitalIntegrand X f := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        simp only [orbitalIntegrand_mk]
        apply clopenCutoff_apply_of_mem
        simpa only [conjugationHomeomorph_apply, inv_inv] using (hInv g⁻¹ X).mpr hXV
    rw [hEq, ← orbitalDistribution_apply X ν hconv f]
    exact hf X hX μG μH ν hν hconv
  · have hEq : orbitalIntegrand X (BruhatCompatibleSupport.clopenCutoff hV f) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        simp only [orbitalIntegrand_mk, Pi.zero_apply]
        apply clopenCutoff_apply_of_notMem
        simpa only [conjugationHomeomorph_apply, inv_inv] using (hInv g⁻¹ X).not.mpr hXV
    simp [hEq]

omit [Ring A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem support_clopenCutoff_subset {V : Set A} (hV : IsClopen V) (f : SchwartzBruhat A) :
    support (clopenCutoff hV f : A → ℂ) ⊆ support (f : A → ℂ) ∩ V := by
  intro x hx
  by_cases hxV : x ∈ V
  · exact ⟨fun h => hx ((clopenCutoff_apply_of_mem hV f hxV).trans h), hxV⟩
  · exact False.elim (hx (clopenCutoff_apply_of_notMem hV f hxV))

/-- A distribution annihilates a regular-orbital-vanishing test if each point of its support
has a clopen invariant neighbourhood on which the same annihilation property holds. -/
def ClopenDensityGluingStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    ∀ (f : SchwartzBruhat A) (T : Distribution A), RegularOrbitalVanishing F A f →
      (∀ x ∈ support (f : A → ℂ), ∃ V : Set A, IsClopen V ∧ x ∈ V ∧
        (∀ (u : Aˣ) (X : A), conjugationHomeomorph u X ∈ V ↔ X ∈ V) ∧
        (∀ g : SchwartzBruhat A, support (g : A → ℂ) ⊆ V → RegularOrbitalVanishing F A g → T g = 0)) →
      T f = 0

/-- Glue local annihilation on a clopen cover using a test predicate preserved by
cutoff to each member and its complement. -/
theorem clopenDensityGluing_of_cutoffs {X : Type v} [TopologicalSpace X]
    (p : SchwartzBruhat X → Prop) (f : SchwartzBruhat X) (T : Distribution X) (hf : p f)
    (hloc : ∀ x ∈ support (f : X → ℂ), ∃ (V : Set X) (hV : IsClopen V),
      x ∈ V ∧ (∀ g, p g → p (clopenCutoff hV g) ∧ p (clopenCutoff hV.compl g)) ∧
        (∀ g : SchwartzBruhat X, support (g : X → ℂ) ⊆ V → p g → T g = 0)) :
    T f = 0 := by
  classical
  let I := support (f : X → ℂ)
  choose V hV hxV hCut hZero using fun x : I => hloc x.val x.property
  have hI : IsCompact I := by
    rw [show I = tsupport (f : X → ℂ) from (Hecke.TestFunction.tsupport_eq_support f).symm]
    exact f.hasCompactSupport
  have hCover : I ⊆ ⋃ i : I, V i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hI.elim_finite_subcover V (fun i => (hV i).2) hCover
  suffices h : ∀ (s : Finset I) (g : SchwartzBruhat X),
      support (g : X → ℂ) ⊆ ⋃ i ∈ s, V i → p g → T g = 0 from
    h t f ht hf
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have h : g = 0 := Hecke.TestFunction.ext fun x => by
      by_contra hx
      have hx' := hg (show x ∈ support (g : X → ℂ) from hx)
      simp at hx'
    rw [h, map_zero]
  | insert i s _ ih =>
    intro g hg hgorb
    let g₁ := clopenCutoff (hV i) g
    let g₂ := clopenCutoff ((hV i).compl) g
    have hSum : g = g₁ + g₂ := by
      apply Hecke.TestFunction.ext
      intro x
      change g x = g₁ x + g₂ x
      by_cases hx : x ∈ V i
      · rw [clopenCutoff_apply_of_mem (hV i) g hx,
          clopenCutoff_apply_of_notMem (hV i).compl g (not_not_intro hx), add_zero]
      · rw [clopenCutoff_apply_of_notMem (hV i) g hx,
          clopenCutoff_apply_of_mem (hV i).compl g hx, zero_add]
    have h₁ : T g₁ = 0 := hZero i g₁ (fun _ hx => (support_clopenCutoff_subset _ _ hx).2)
      (hCut i g hgorb).1
    have h₂ : T g₂ = 0 := by
      apply ih g₂ ?_ (hCut i g hgorb).2
      intro x hx
      obtain ⟨hxg, hxi⟩ := support_clopenCutoff_subset (hV i).compl g hx
      have hu := hg hxg
      rw [Finset.set_biUnion_insert] at hu
      exact hu.resolve_left hxi
    rw [hSum, map_add, h₁, h₂, add_zero]

theorem clopenDensityGluing : ClopenDensityGluingStatement.{u, v} := by
  intro F _ A _ _ _ _ _ _ _ f T hf hloc
  apply clopenDensityGluing_of_cutoffs (RegularOrbitalVanishing F A) f T hf
  intro x hx
  obtain ⟨V, hV, hxV, hInv, hZero⟩ := hloc x hx
  exact ⟨V, hV, hxV, fun _ hg => ⟨hg.clopenCutoff hV hInv,
    hg.clopenCutoff hV.compl fun u X => (hInv u X).not⟩, hZero⟩

end Langlands.HarmonicAnalysis.UnitConjugation
