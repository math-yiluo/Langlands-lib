import Langlands.Stabilization.Ordinary.Local.SplitFrobenius
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Degree-one primes above split places -/

open Langlands.Global Langlands.GaloisRepresentation
open Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

private theorem splitBelow (F : Type u) {E : Type v} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (w : FinitePlace E)
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hn : (residueCardinality w).Prime) :
    SplitsCompletelyAt (N := E) (w.under (𝓞 F)) := by
  let v := w.under (𝓞 F)
  have hv : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hf : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have h := Nat.prime_iff.mp hn
    unfold residueCardinality at h
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal] at h
    exact (prime_pow_iff.mp h).2
  intro w' hw'
  rw [localDegree_eq v w',
    Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal w'.asIdeal w.asIdeal (E ≃ₐ[F] E),
    Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal w'.asIdeal w.asIdeal (E ≃ₐ[F] E),
    he, hf, one_mul]

private theorem hitsClass {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {R : Set G}
    (hd : Dense {g | ∃ r ∈ R, ∃ t : G, t * r * t⁻¹ = g})
    (π : G →* Γ) (hc : Continuous π) (hs : Function.Surjective π)
    (g : Γ) : ∃ h : Γ, h * g * h⁻¹ ∈ π '' R := by
  obtain ⟨a, ha⟩ := hs g
  obtain ⟨b, hb, r, hr, t, rfl⟩ := dense_iff_inter_open.mp hd (π ⁻¹' {g})
    ((isOpen_discrete _).preimage hc) ⟨a, ha⟩
  change π (t * r * t⁻¹) = g at hb
  refine ⟨(π t)⁻¹, r, hr, ?_⟩
  rw [← hb, map_mul, map_mul, map_inv]
  group

theorem splitFrobenius : SplitFrobeniusStatement.{u,v,w} := by
  classical
  intro F E _ _ _ _ _ _ V S R
  suffices hd : Dense {g | ∃ r ∈ R, ∃ t : Field.absoluteGaloisGroup E, t * r * t⁻¹ = g}
    from ⟨hd, fun _ _ _ _ => hitsClass hd⟩
  let U := V.biUnion fun v => Finset.univ.image
    (fun w : FinitePlacesAbove E v => w.val)
  let B := (finite_setOf_ramificationIdx_ne_one F E).toFinset
  apply (dense_conjugates_globalGeometricFrobenius_degreeOne (S ∪ U ∪ B)).mono
  rintro g ⟨w, hw, hp, t, ht⟩
  simp only [Finset.mem_union, not_or] at hw
  have hv : w.under (𝓞 F) ∉ V := by
    intro hv
    apply hw.1.2
    exact Finset.mem_biUnion.mpr ⟨_, hv, Finset.mem_image.mpr ⟨⟨w, ⟨rfl⟩⟩,
      Finset.mem_univ _, rfl⟩⟩
  have he : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    by_contra h
    exact hw.2 ((finite_setOf_ramificationIdx_ne_one F E).mem_toFinset.mpr h)
  exact ⟨_, ⟨w, hw.1.1, hv, splitBelow F w he hp, rfl⟩, t, ht⟩

end Langlands.Stabilization.Ordinary.Local
