import Langlands.Correspondence.Laumon.SlopeIntegralityReductionStatement
import Langlands.Correspondence.LadicInvariantSubspace
import Langlands.Correspondence.Laumon.FiniteInertiaComplexModel
import Langlands.Correspondence.Laumon.SlopeSummandTwist
import Langlands.Galois.CoefficientIdentification

/-!
# Proof of the reduction of the integrality of ℓ-adic slopes

This module proves `SlopeIntegralityReductionStatement`: the exactness of the slope
decomposition, the finite model of the positive breaks and the integrality of the Swan
conductor of finite inertia imply `SlopeIntegralityStatement`.
-/

noncomputable section

universe u₁ u₂ u₃ u₄

open ValuativeRel
open Langlands.Ramification Langlands.Ramification.Local
open Langlands.Henniart.LocalNumerical
open Langlands.LocalGalois.SepClosed (absoluteInertia)

namespace Langlands.Henniart.Laumon

/-- The key step of Laumon's Théorème (2.1.2.6): for `μ` real and an inertia-stable subspace
`W` of the slope summand `V_μ`, the number `μ · dim W` is a natural number. For `μ > 0` the
subspace `W`, as a representation of inertia, has fixed space `0` under `G^u` for
`0 < u ≤ μ` and is fixed by `G^u` for `u > μ`; its finite model has a complex model at a
finite level with the same fixed-space dimensions (so with the single upper break `μ` when
`W ≠ 0`, and with no break when `W = 0`), whose Swan conductor `μ · dim W` is a natural
number. -/
theorem exists_nat_mul_finrank_of_le_slopeSummand
    (hFIPBM : FiniteInertiaPositiveBreakModelStatement.{u₁, u₂, u₄})
    (hFSI : FiniteInertiaSwanIntegralityStatement.{u₁, u₂, u₄})
    (K : Type u₁) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (Ω : Type u₂) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (H : Type u₃) [Group H] [TopologicalSpace H] (f : H →* (Ω ≃ₐ[K] Ω))
    (hemb : Topology.IsEmbedding f) (hI : absoluteInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, u₃, u₄} (PadicAlgCl ℓ) H)
    (hcont : IsLadicContinuous ℓ A) (hfin : IsLadicDefinedOverFiniteExtension ℓ A)
    (hpure : ∀ μ : ℝ, 0 < μ → slopeSummand f A μ ⊓
      fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω μ).comap f) = ⊥)
    (μ : ℝ) (W : Submodule (PadicAlgCl ℓ) A) (hWμ : W ≤ slopeSummand f A μ)
    (hstab : ∀ h : H, f h ∈ absoluteInertia K Ω → ∀ w ∈ W, A.representation h w ∈ W) :
    ∃ n : ℕ, μ * (Module.finrank (PadicAlgCl ℓ) W : ℝ) = n := by
  rcases lt_trichotomy μ 0 with hneg | hzero | hμ
  · have hbot : slopeSummand f A μ = ⊥ := by
      unfold slopeSummand
      split_ifs with h1 h2
      · exact absurd h1 hneg.ne
      · exact absurd h2 (not_lt.mpr hneg.le)
      · rfl
    have hW : W = ⊥ := le_bot_iff.mp (hbot ▸ hWμ)
    exact ⟨0, by simp [hW]⟩
  · exact ⟨0, by simp [hzero]⟩
  -- The inverse of `f` on inertia.
  let ψ : absoluteInertia K Ω →* H :=
    (MonoidHom.ofInjective hemb.injective).symm.toMonoidHom.comp (Subgroup.inclusion hI)
  have hfψ (σ : absoluteInertia K Ω) : f (ψ σ) = σ :=
    MonoidHom.apply_ofInjective_symm hemb.injective _
  have hψc : Continuous ψ := by
    rw [hemb.continuous_iff]
    have : (f ∘ ψ) = fun σ : absoluteInertia K Ω => (σ : Ω ≃ₐ[K] Ω) := funext hfψ
    rw [this]
    exact continuous_subtype_val
  have hW' : ∀ (σ : absoluteInertia K Ω), ∀ w ∈ W, A.representation (ψ σ) w ∈ W :=
    fun σ w hw => hstab (ψ σ) (by rw [hfψ]; exact σ.2) w hw
  let A' := stableSubspaceRepresentation ℓ A ψ W hW'
  have hA'c : IsLadicContinuous ℓ A' :=
    isLadicContinuous_stableSubspaceRepresentation A ψ W hW' hψc hcont
  have hA'f : IsLadicDefinedOverFiniteExtension ℓ A' :=
    isLadicDefinedOverFiniteExtension_stableSubspaceRepresentation A ψ W hW' hfin
  -- The fixed spaces of the positive upper groups on `W`.
  have hsplus : W ≤ fixedVectors A.representation ((upperPlusRamificationGroup K Ω μ).comap f) := by
    refine hWμ.trans ?_
    unfold slopeSummand
    split_ifs with h1
    · exact absurd h1 hμ.ne'
    · exact inf_le_left
  have hhigh (u : ℝ) (hu : μ < u) :
      W ⊓ fixedVectors A.representation
        (((localAbsoluteUpperRamificationGroup K Ω u).comap (absoluteInertia K Ω).subtype).map ψ) =
        W := by
    refine inf_eq_left.mpr fun v hv => ?_
    change ∀ h : ↥(((localAbsoluteUpperRamificationGroup K Ω u).comap
      (absoluteInertia K Ω).subtype).map ψ), A.representation h.val v = v
    rintro ⟨_, ⟨σ, hσ, rfl⟩⟩
    have hmem : f (ψ σ) ∈ upperPlusRamificationGroup K Ω μ := by
      rw [hfψ]
      refine Subgroup.le_topologicalClosure _ ?_
      exact (le_iSup₂_of_le u hu le_rfl : localAbsoluteUpperRamificationGroup K Ω u ≤ _) hσ
    exact hsplus hv ⟨ψ σ, hmem⟩
  have hlow (u : ℝ) (hu0 : 0 < u) (hu : u ≤ μ) :
      W ⊓ fixedVectors A.representation
        (((localAbsoluteUpperRamificationGroup K Ω u).comap (absoluteInertia K Ω).subtype).map ψ) =
        ⊥ := by
    rw [eq_bot_iff, ← hpure μ hμ]
    rintro v ⟨hvW, hv⟩
    refine ⟨hWμ hvW, ?_⟩
    change ∀ h : ↥((localAbsoluteUpperRamificationGroup K Ω μ).comap f),
      A.representation h.val v = v
    rintro ⟨h, hh⟩
    have hhu : f h ∈ localAbsoluteUpperRamificationGroup K Ω u :=
      localAbsoluteUpperRamificationGroup_antitone K Ω hu hh
    have hhI : f h ∈ absoluteInertia K Ω :=
      localAbsoluteUpperRamificationGroup_le_absoluteInertia K Ω hu0.le hhu
    let σ : absoluteInertia K Ω := ⟨f h, hhI⟩
    have hψσ : ψ σ = h := hemb.injective (hfψ σ)
    have := hv ⟨ψ σ, ⟨σ, hhu, rfl⟩⟩
    change A.representation (ψ σ) v = v at this
    rw [hψσ] at this
    exact this
  -- The finite model and its complex model at a finite level.
  obtain ⟨B, hBc, -, hBfin, hBrank, hBfix⟩ := hFIPBM K Ω ℓ hℓ A' hA'c hA'f
  obtain ⟨L, V, _, _, _, ρ, hVrank, hρfix⟩ :=
    exists_finiteInertia_complexModel K Ω (Langlands.GaloisRepresentation.padicAlgClComplexEquiv ℓ)
      B hBc hBfin
  have hdim (u : ℝ) (hu : 0 < u) :
      Module.finrank ℂ (inertiaUpperFixedVectors (SepClosed.finiteTopologicalData K Ω L) K ρ u) =
        Module.finrank (PadicAlgCl ℓ) ↥(W ⊓ fixedVectors A.representation
          (((localAbsoluteUpperRamificationGroup K Ω u).comap (absoluteInertia K Ω).subtype).map ψ)) := by
    rw [hρfix u hu.le, hBfix u hu]
    exact finrank_fixedVectors_stableSubspaceRepresentation A ψ W hW' _
  have hVW : Module.finrank ℂ V = Module.finrank (PadicAlgCl ℓ) W := by
    rw [hVrank, hBrank]
    rfl
  have hswan := inertiaSwanConductor_eq_of_single_break_finiteGalois K Ω L ρ hμ
    (fun u hu0 hu => by
      rw [← Submodule.finrank_eq_zero, hdim u hu0, hlow u hu0 hu, finrank_bot])
    (fun u hu => by
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim u (hμ.trans hu), hhigh u hu, hVW])
  obtain ⟨s, hs⟩ := hFSI K L V ρ
  refine ⟨s, ?_⟩
  rw [← hVW, ← hswan]
  change ((inertiaSwanConductor (localTopologicalData K L) K ρ : ℚ) : ℝ) = s
  rw [hs]
  simp

/-- **Laumon, Théorème (2.1.2.6), from its inputs.** -/
theorem slopeIntegralityReduction : SlopeIntegralityReductionStatement.{u₁, u₂, u₃, u₄} := by
  intro hSE hFIPBM hFSI K _ _ _ _ Ω _ _ _ ℓ _ hℓ H _ _ f hemb hI A hcont hfin
  have hwild : localWildInertia K Ω ≤ f.range :=
    (localWildInertia_le_absoluteInertia K Ω).trans hI
  obtain ⟨hSEA, -, -⟩ := hSE K Ω ℓ hℓ H f hemb hwild
  obtain ⟨hsupp, -, hstable, hpure, -, -⟩ := hSEA A hcont hfin
  have key := exists_nat_mul_finrank_of_le_slopeSummand hFIPBM hFSI K Ω ℓ hℓ H f hemb hI A
    hcont hfin hpure
  have keyV (μ : ℝ) : ∃ n : ℕ,
      μ * (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ) = n :=
    key μ _ le_rfl (fun h _ w hw => hstable μ h w hw)
  refine ⟨fun μ hμ => ?_, fun μ W hW hWs => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := keyV μ
    have hd : 0 < Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) :=
      Nat.pos_of_ne_zero fun h => hμ (Submodule.finrank_eq_zero.mp h)
    refine ⟨(n : ℚ) / Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ), ?_⟩
    have hd' : (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ) ≠ 0 := by
      exact_mod_cast hd.ne'
    push_cast
    rw [← hn]
    field_simp
  · obtain ⟨n, hn⟩ := key μ W hW hWs
    exact ⟨n, by rw [hn]; simp⟩
  · choose N hN using keyV
    have hsuppN : (Function.support N).Finite := by
      refine hsupp.subset fun μ hμ => ?_
      intro hbot
      apply hμ
      have h0 := hN μ
      rw [show slopeSummand f A μ = ⊥ from hbot, finrank_bot] at h0
      exact_mod_cast (by simpa using h0.symm : (N μ : ℝ) = 0)
    refine ⟨∑ᶠ μ, N μ, ?_⟩
    have hcast := (Nat.castAddMonoidHom ℝ).map_finsum hsuppN
    simp only [Nat.coe_castAddMonoidHom] at hcast
    rw [ladicSwan, hcast]
    exact finsum_congr fun μ => hN μ


end Langlands.Henniart.Laumon
