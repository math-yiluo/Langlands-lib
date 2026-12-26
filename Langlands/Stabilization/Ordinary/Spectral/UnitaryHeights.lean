import Langlands.Stabilization.Ordinary.Spectral.CharacterTwists

/-! # From the expansion on compact tests to unitary character height estimates -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι Y : Type*} [TopologicalSpace Y] {p : ι → Y}

section Expansion

variable {B : Type*} [AddCommGroup B] {D : HeightChart G B} (O : OrbitalChart D ι)
  (Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c)))
  (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))

/-- Generators on compact tests for the virtual character expansion. The first
alternative is a real height twist of a tempered form with unitary central
character. The second factors through an orbital constant term. -/
def virtualFamily : Set (Distribution G) :=
  {U | (∃ T ∈ temp, ∃ ω : Subgroup.center G → ℂ, (∀ z, ‖ω z‖ = 1) ∧
          T.comp O.compact.classOf ∈ centralSpace centralTranslation ω ∧
          ∃ l : B →+ ℝ, U = (T.comp O.compact.classOf).comp (realHeightTwist D l)) ∨
       ((∃ ω, U ∈ centralSpace centralTranslation ω) ∧
          ∃ (A : Tests.{u,v}) (C : O.compact.Q →ₗ[ℂ] A.Q) (F : A.Q →ₗ[ℂ] ℂ),
            (∀ i, ∃ c, ∃ τ ∈ Ind c, τ.val = (A.eval i).comp C) ∧
            U = (F.comp C).comp O.compact.classOf)}

theorem virtualFamily_central (U : Distribution G) (hu : U ∈ virtualFamily.{u,v} O Ind temp) :
    ∃ ω, U ∈ centralSpace centralTranslation ω := by
  rcases hu with ⟨T, _, ω, _, ht, l, rfl⟩ | ⟨h, _⟩
  · exact ⟨_, realHeightTwist_central D l ht⟩
  · exact h

/-- Select the unitary central character on tests before passing to the
orbital quotient. This needs no translation action on the quotient. -/
theorem descent_of_virtualFamily
    (hZ : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    {U : Distribution G} (hu : U ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    {ω : Subgroup.center G → ℂ} (hω : ∀ z, ‖ω z‖ = 1)
    (hw : U ∈ centralSpace centralTranslation ω) :
    ∃ T ∈ Submodule.span ℂ temp ⊔ (inducedKernel O Ind).dualAnnihilator,
      T.comp O.compact.classOf = U := by
  have h : U ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp) ⊓
      centralSpace centralTranslation ω := ⟨hu, hw⟩
  rw [span_inf_centralSpace _ _ (virtualFamily_central O Ind temp)] at h
  change U ∈ (Submodule.span ℂ temp ⊔ (inducedKernel O Ind).dualAnnihilator).map
    O.compact.classOf.dualMap
  refine Submodule.span_le.mpr ?_ h
  rintro W ⟨⟨T, ht, ν, hν, hc, l, rfl⟩ | ⟨_, A, C, F, hc, rfl⟩, he⟩
  · exact ⟨T, Submodule.mem_sup_left (Submodule.subset_span ht),
      (realHeightTwist_eq_of_unitary D l hZ hν hω hc he).symm⟩
  · exact ⟨F.comp C, Submodule.mem_sup_right (comp_mem_annihilator O Ind C hc F), rfl⟩

end Expansion

variable [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : AddSubgroup E} {D : HeightChart G Λ} (O : OrbitalChart D ι)
  {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
  {temp : Set (O.compact.Q →ₗ[ℂ] ℂ)} {h : Y → Λ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (dg : Measure G) [dg.IsHaarMeasure]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)

/-- Decay for the actual distribution character of a unitarizable
irreducible admissible representation on almost compact representatives. -/
theorem rapid_unitary (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hZ : ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ ∃ z : Subgroup.center G,
      D.linear (Additive.ofMul (z : G)) = n • D.linear (Additive.ofMul g))
    (hexp : Character.distribution dg π hπ ∈ Submodule.span ℂ (virtualFamily.{u,v} O Ind temp))
    (hl : IsLocallyConstant h) (hh : ∀ i, O.ht i = h (p i))
    (φ : D.ac) (hx : IsCuspidalOn O h Ind (O.almost.classOf φ))
    (hs : IsSchwartzClass O temp (O.almost.classOf φ)) :
    Rapid (L := Λ.toIntSubmodule) (heightCoefficient D (Character.distribution dg π hπ) φ) := by
  obtain ⟨ω, hω, hw⟩ := distribution_unitary dg π hπ hi hu
  obtain ⟨T, ht, he⟩ := descent_of_virtualFamily O Ind temp hZ hexp hω hw
  rw [← he]
  exact rapid_mod_induced O hl hh hx hs ht

end Langlands.Stabilization.Ordinary.Spectral
