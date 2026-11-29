import Langlands.Correspondence.Laumon.SlopeCalculus

/-!
# Continuity, finite models and the slope of a character line

For a unit-valued character `χ : H →* E^×`, `E = ℚ̄_ℓ`, the line `ladicCharacterLine χ` is `E`
with `h` acting by multiplication by `χ h`. This module records three elementary facts about it.

* If the kernel of `χ` is open, the line is a continuous ℓ-adic representation
  (`isLadicContinuous_ladicCharacterLine`): its action is locally constant.
* If the values of `χ` lie in a finite extension `L` of `ℚ_ℓ` inside `E`, the line has a finite
  model over `L` (`isLadicDefinedOverFiniteExtension_ladicCharacterLine`).
* For a character of the Galois group `Gal(Ω/K)` of a nonarchimedean local field with closed
  kernel, if `χ` is nontrivial on `G^μ` for some `μ > 0` and trivial on `G^v` for all `v > μ`,
  then the slope-`λ` summand of the line (Laumon 1987, (2.1.2.4)) is the whole line for `λ = μ`
  and zero otherwise, so the line has the single slope `μ` and Swan conductor `μ`
  (`slopeSupport_ladicCharacterLine_of_break`, `ladicSwan_ladicCharacterLine_of_break`). This
  is the rank-one case of Laumon (2.1.2.5): the Swan conductor of a character is its upper
  ramification break.
-/

noncomputable section

universe uK uΩ uH

open ValuativeRel Topology
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

namespace Langlands.Henniart.Laumon

section Line

variable {H : Type uH} [Group H] {ℓ : ℕ} [Fact ℓ.Prime] (χ : H →* (PadicAlgCl ℓ)ˣ)

instance : Nontrivial (ladicCharacterLine χ) :=
  inferInstanceAs (Nontrivial (PadicAlgCl ℓ))

/-- The kernel of `χ` acts trivially on the line. -/
theorem ladicCharacterLine_representation_eq_one {h : H} (hh : h ∈ χ.ker) :
    (ladicCharacterLine χ).representation h = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [ladicCharacterLine_representation_apply, (MonoidHom.mem_ker).mp hh, Units.val_one, one_smul]
  rfl

/-- A character with open kernel gives a continuous ℓ-adic line. -/
theorem isLadicContinuous_ladicCharacterLine [TopologicalSpace H] [IsTopologicalGroup H]
    (hχ : IsOpen (χ.ker : Set H)) : IsLadicContinuous ℓ (ladicCharacterLine χ) := by
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) (ladicCharacterLine χ)) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) (ladicCharacterLine χ))
  show Continuous (ladicCharacterLine χ).representation
  refine IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hg : g ∈ (fun x => g⁻¹ * x) ⁻¹' (χ.ker : Set H) := by
    change g⁻¹ * g ∈ χ.ker
    rw [inv_mul_cancel]
    exact one_mem _
  filter_upwards [(hχ.preimage (continuous_const_mul g⁻¹)).mem_nhds hg] with x hx
  rw [show x = g * (g⁻¹ * x) from (mul_inv_cancel_left g x).symm, map_mul,
    ladicCharacterLine_representation_eq_one χ hx, mul_one]

/-- A character with values in a finite extension `L` of `ℚ_ℓ` gives a line defined over `L`. -/
theorem isLadicDefinedOverFiniteExtension_ladicCharacterLine
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ h, (χ h : PadicAlgCl ℓ) ∈ L) :
    IsLadicDefinedOverFiniteExtension ℓ (ladicCharacterLine χ) := by
  refine ⟨L, inferInstance, Module.finBasis _ _, fun g i j => ?_⟩
  rw [ladicCharacterLine_representation_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self]
  refine L.mul_mem (hL g) ?_
  rw [Finsupp.single_apply]
  split_ifs
  exacts [L.one_mem, L.zero_mem]

/-- An element acting nontrivially fixes no nonzero vector of the line. -/
theorem fixedVectors_ladicCharacterLine_eq_bot {S : Subgroup H} {σ : H} (hσ : σ ∈ S)
    (hχ : χ σ ≠ 1) : fixedVectors (ladicCharacterLine χ).representation S = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h1 : (ladicCharacterLine χ).representation σ v = v := hv ⟨σ, hσ⟩
  rw [ladicCharacterLine_representation_apply] at h1
  have hc : (χ σ : PadicAlgCl ℓ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h => hχ (Units.ext h)
  have h2 : ((χ σ : PadicAlgCl ℓ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp h2).resolve_left hc

/-- A subgroup in the kernel fixes the whole line. -/
theorem fixedVectors_ladicCharacterLine_eq_top {S : Subgroup H} (hS : S ≤ χ.ker) :
    fixedVectors (ladicCharacterLine χ).representation S = ⊤ := by
  rw [eq_top_iff]
  intro v _ g
  change (ladicCharacterLine χ).representation g.1 v = v
  rw [ladicCharacterLine_representation_eq_one χ (hS g.2)]
  rfl

/-- An element acting nontrivially makes the coinvariant kernel the whole line. -/
theorem coinvariantsKer_ladicCharacterLine_eq_top {S : Subgroup H} {σ : H} (hσ : σ ∈ S)
    (hχ : χ σ ≠ 1) :
    Representation.Coinvariants.ker
      ((ladicCharacterLine χ).representation.comp S.subtype) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hc : (χ σ : PadicAlgCl ℓ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h => hχ (Units.ext h)
  refine Representation.Coinvariants.mem_ker_of_eq ⟨σ, hσ⟩
    (((χ σ : PadicAlgCl ℓ) - 1)⁻¹ • v) v ?_
  change (ladicCharacterLine χ).representation σ (((χ σ : PadicAlgCl ℓ) - 1)⁻¹ • v) -
    ((χ σ : PadicAlgCl ℓ) - 1)⁻¹ • v = v
  rw [ladicCharacterLine_representation_apply, smul_smul, ← sub_smul, ← sub_one_mul,
    mul_inv_cancel₀ hc, one_smul]

/-- A subgroup in the kernel has zero coinvariant kernel. -/
theorem coinvariantsKer_ladicCharacterLine_eq_bot {S : Subgroup H} (hS : S ≤ χ.ker) :
    Representation.Coinvariants.ker
      ((ladicCharacterLine χ).representation.comp S.subtype) = ⊥ := by
  rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
  rintro _ ⟨⟨g, v⟩, rfl⟩
  change (ladicCharacterLine χ).representation g.1 v - v = 0
  rw [ladicCharacterLine_representation_eq_one χ (hS g.2)]
  exact sub_self v

end Line

section Slope

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- A closed subgroup containing every `G^v`, `v > μ`, contains `G^{μ+}`. -/
theorem upperPlusRamificationGroup_le_of_isClosed {μ : ℝ} {S : Subgroup (Ω ≃ₐ[K] Ω)}
    (hS : ∀ v, μ < v → localAbsoluteUpperRamificationGroup K Ω v ≤ S)
    (hclosed : IsClosed (S : Set (Ω ≃ₐ[K] Ω))) : upperPlusRamificationGroup K Ω μ ≤ S :=
  Subgroup.topologicalClosure_minimal _ (iSup₂_le hS) hclosed

variable (χ : (Ω ≃ₐ[K] Ω) →* (PadicAlgCl ℓ)ˣ)

/-- If `χ` has closed kernel, is nontrivial on `G^μ` for some `μ > 0` and is trivial on every
`G^v` with `v > μ`, then the slope summands of its line are the whole line at `μ` and zero
elsewhere. -/
theorem slopeSummand_ladicCharacterLine_of_break {μ : ℝ} (hμ : 0 < μ)
    (hne : ∃ σ ∈ localAbsoluteUpperRamificationGroup K Ω μ, χ σ ≠ 1)
    (htriv : ∀ v, μ < v → localAbsoluteUpperRamificationGroup K Ω v ≤ χ.ker)
    (hclosed : IsClosed (χ.ker : Set (Ω ≃ₐ[K] Ω))) (μ' : ℝ) :
    slopeSummand (MonoidHom.id _) (ladicCharacterLine χ) μ' = if μ' = μ then ⊤ else ⊥ := by
  obtain ⟨σ, hσ, hχσ⟩ := hne
  rcases lt_trichotomy μ' 0 with h0 | rfl | h0
  · rw [slopeSummand, ite_eq_right h0.ne, ite_eq_right (not_lt.mpr h0.le),
      ite_eq_right (by linarith)]
  · rw [slopeSummand, ite_eq_left rfl, ite_eq_right hμ.ne]
    exact fixedVectors_ladicCharacterLine_eq_bot χ
      (S := (localWildInertia K Ω).comap (MonoidHom.id _))
      (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hμ hσ) hχσ
  · rw [slopeSummand, ite_eq_right h0.ne', ite_eq_left h0]
    rcases lt_trichotomy μ' μ with h1 | rfl | h1
    · rw [ite_eq_right h1.ne, fixedVectors_ladicCharacterLine_eq_bot χ
        (S := (upperPlusRamificationGroup K Ω μ').comap (MonoidHom.id _))
        (localAbsoluteUpperRamificationGroup_le_upperPlus K Ω h1 hσ) hχσ, bot_inf_eq]
    · rw [ite_eq_left rfl, fixedVectors_ladicCharacterLine_eq_top χ
        (S := (upperPlusRamificationGroup K Ω μ').comap (MonoidHom.id _))
        (upperPlusRamificationGroup_le_of_isClosed htriv hclosed),
        coinvariantsKer_ladicCharacterLine_eq_top χ (S := (localAbsoluteUpperRamificationGroup
          K Ω μ').comap (MonoidHom.id _)) hσ hχσ, top_inf_eq]
    · rw [ite_eq_right h1.ne', coinvariantsKer_ladicCharacterLine_eq_bot χ
        (S := (localAbsoluteUpperRamificationGroup K Ω μ').comap (MonoidHom.id _))
        (htriv μ' h1), inf_bot_eq]

/-- Under the hypotheses of `slopeSummand_ladicCharacterLine_of_break`, the line has the single
slope `μ`. -/
theorem slopeSupport_ladicCharacterLine_of_break {μ : ℝ} (hμ : 0 < μ)
    (hne : ∃ σ ∈ localAbsoluteUpperRamificationGroup K Ω μ, χ σ ≠ 1)
    (htriv : ∀ v, μ < v → localAbsoluteUpperRamificationGroup K Ω v ≤ χ.ker)
    (hclosed : IsClosed (χ.ker : Set (Ω ≃ₐ[K] Ω))) :
    slopeSupport (MonoidHom.id _) (ladicCharacterLine χ) = {μ} := by
  ext μ'
  change slopeSummand (MonoidHom.id _) (ladicCharacterLine χ) μ' ≠ ⊥ ↔ μ' = μ
  rw [slopeSummand_ladicCharacterLine_of_break χ hμ hne htriv hclosed]
  split_ifs with h
  · exact iff_of_true top_ne_bot h
  · exact iff_of_false (fun h' => h' rfl) h

/-- Under the hypotheses of `slopeSummand_ladicCharacterLine_of_break`, the Swan conductor of
the line is `μ`. -/
theorem ladicSwan_ladicCharacterLine_of_break {μ : ℝ} (hμ : 0 < μ)
    (hne : ∃ σ ∈ localAbsoluteUpperRamificationGroup K Ω μ, χ σ ≠ 1)
    (htriv : ∀ v, μ < v → localAbsoluteUpperRamificationGroup K Ω v ≤ χ.ker)
    (hclosed : IsClosed (χ.ker : Set (Ω ≃ₐ[K] Ω))) :
    ladicSwan (MonoidHom.id _) (ladicCharacterLine χ) = μ := by
  have hs := slopeSummand_ladicCharacterLine_of_break χ hμ hne htriv hclosed
  rw [ladicSwan, finsum_eq_single _ μ fun μ' h => by
    rw [hs, ite_eq_right h, finrank_bot, Nat.cast_zero, mul_zero]]
  rw [hs, ite_eq_left rfl, finrank_top, finrank_ladicCharacterLine, Nat.cast_one, mul_one]

end Slope

end Langlands.Henniart.Laumon
