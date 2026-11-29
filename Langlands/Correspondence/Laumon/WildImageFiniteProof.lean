import Langlands.Correspondence.Laumon.Slopes
import Langlands.Galois.Local.TameFrobenius
import Langlands.LocalFactor.Ramification.Herbrand.LocalWildRestriction
import Langlands.Representation.LadicCoprimeKernel

/-! # Wild inertia acts through a finite quotient on continuous ℓ-adic representations -/

noncomputable section

namespace Langlands.Henniart.Laumon

open ValuativeRel Topology
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia
  absoluteFiniteRestriction)

universe u₁ u₂ u₃ u₄

/-- For `ℓ` different from the residue characteristic, a continuous ℓ-adic representation of a
group `H` embedded in the Galois group of a nonarchimedean local field is trivial on the elements
of wild inertia that act trivially on some finite Galois subextension, has finite image on wild
inertia, and is trivial on some absolute upper ramification group `G^u` with `u > 0`. -/
theorem wildImageFinite : WildImageFiniteStatement.{u₁, u₂, u₃, u₄} := by
  intro K _ _ _ _ Ω _ _ _ ℓ _ hℓp H _ _ f hemb _hrange A hcont _hdef
  have hℓ : ℓ.Prime := Fact.out
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hcop : Nat.Coprime ℓ (ringChar 𝓀[K]) := by
    rw [Nat.coprime_primes hℓ hp]
    intro h
    apply hℓp
    rw [h]
    exact ringChar.Nat.cast_ringChar
  have hℓ0 : ((ℓ : ℕ) : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ1 : ‖((ℓ : ℕ) : PadicAlgCl ℓ)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  -- Every neighbourhood of `1` in `H` contains the elements acting trivially on some finite
  -- Galois subextension.
  have hpull : ∀ U ∈ 𝓝 (1 : H), ∃ L : FiniteGaloisIntermediateField K Ω,
      ∀ h : H, absoluteFiniteRestriction K Ω L (f h) = 1 → h ∈ U := by
    intro U hU
    rw [hemb.isInducing.nhds_eq_comap, map_one] at hU
    obtain ⟨U', hU', hsub⟩ := Filter.mem_comap.mp hU
    obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U').mp hU'
    exact ⟨L, fun h h1 => hsub (hL ((FiniteGaloisIntermediateField.mem_fixingSubgroup_iff _ L).mpr h1))⟩
  have hN : ∀ U ∈ 𝓝 (1 : H), ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ (N : Set H) ⊆ U := by
    intro U hU
    obtain ⟨L, hL⟩ := hpull U hU
    let φ : H →* Gal(L/K) := (absoluteFiniteRestriction K Ω L).toMonoidHom.comp f
    exact ⟨φ.ker, φ.normal_ker, inferInstance, fun h hh => hL h (φ.mem_ker.mp hh)⟩
  obtain ⟨U, hU, hUρ⟩ := LadicMonodromy.exists_mem_nhds_forall_eq_one_of_coprime_pow_mem
    hℓ0 hℓ1 hN A.representation hcont
  obtain ⟨L, hL⟩ := hpull U hU
  -- Clause 1: wild elements acting trivially on `L` act trivially on `V`.
  have h1 : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1 := by
    intro h hw hL1
    refine hUρ h (hL h hL1) fun W hW => ?_
    obtain ⟨M, hM⟩ := hpull W hW
    obtain ⟨a, ha⟩ := Ramification.Local.exists_pow_eq_one_of_mem_localWildInertia K Ω hw M
    refine ⟨ringChar 𝓀[K] ^ a, Nat.Coprime.pow_right a hcop, hM _ ?_⟩
    rw [map_pow, map_pow]
    exact ha
  refine ⟨⟨L, h1⟩, ?_, ?_⟩
  · -- Clause 2: finite image of wild inertia.
    exact LadicMonodromy.image_finite_of_forall_eq_one A.representation
      ((absoluteFiniteRestriction K Ω L).toMonoidHom.comp f) ((localWildInertia K Ω).comap f)
      fun h hh hL1 => h1 h hh hL1
  · -- Clause 3: some `G^u` with `u > 0` acts trivially.
    obtain ⟨u, hu, hu1⟩ :=
      Ramification.Local.exists_pos_forall_absoluteFiniteRestriction_eq_one K Ω L
    exact ⟨u, hu, fun h hh => h1 h
      (Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hu hh)
      (hu1 _ hh)⟩

end Langlands.Henniart.Laumon
