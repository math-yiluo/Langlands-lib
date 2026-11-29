import Langlands.Correspondence.Laumon.SlopeCalculus
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# Invariance of the slope decomposition under unramified twists and transport of structure

Laumon 1987, (2.1.2.4)–(2.1.2.5), p. 152, and Serre, *Local Fields*, IV §3: the slope summands
of an ℓ-adic representation are unchanged by twisting with a character trivial on wild inertia,
and are transported by an isomorphism of local fields together with an extension of it to the
separable closures.
-/

noncomputable section

universe uK uΩ uK' uΩ' uH uV

open ValuativeRel
open Langlands.Ramification.Local

namespace Langlands.Henniart.Laumon

section Comparison

variable {R : Type*} [CommRing R] {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
  [Module R V]

/-- Two representations agreeing on a subgroup have the same fixed vectors for it. -/
theorem fixedVectors_eq_of_eqOn {ρ₁ ρ₂ : Representation R G V} {S : Subgroup G}
    (h : ∀ g ∈ S, ρ₁ g = ρ₂ g) : fixedVectors ρ₁ S = fixedVectors ρ₂ S := by
  have : ρ₁.comp S.subtype = ρ₂.comp S.subtype := MonoidHom.ext fun g => h g g.2
  simp only [fixedVectors, this]

/-- Two representations agreeing on a subgroup have the same coinvariant kernels for it. -/
theorem coinvariantsKer_eq_of_eqOn {ρ₁ ρ₂ : Representation R G V} {S : Subgroup G}
    (h : ∀ g ∈ S, ρ₁ g = ρ₂ g) :
    Representation.Coinvariants.ker (ρ₁.comp S.subtype) =
      Representation.Coinvariants.ker (ρ₂.comp S.subtype) := by
  have : ρ₁.comp S.subtype = ρ₂.comp S.subtype := MonoidHom.ext fun g => h g g.2
  rw [this]

end Comparison

section Twist

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The right limits `G^{u+}` with `u ≥ 0` lie in wild inertia. -/
theorem upperPlusRamificationGroup_le_localWildInertia {u : ℝ} (hu : 0 ≤ u) :
    upperPlusRamificationGroup K Ω u ≤ localWildInertia K Ω :=
  Subgroup.topologicalClosure_mono
    (iSup₂_le fun v hv => le_iSup₂_of_le (f := fun (w : ℝ) (_ : 0 < w) =>
      localAbsoluteUpperRamificationGroup K Ω w) v (hu.trans_lt hv) le_rfl)

variable {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]
  (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (χ : H →* (PadicAlgCl ℓ)ˣ)

theorem twist_representation_eq_of_eq_one {h : H} (hχ : χ h = 1) :
    (FiniteRepresentation.twist χ A).representation h = A.representation h := by
  change ((χ h : PadicAlgCl ℓ)) • A.representation h = A.representation h
  rw [hχ, Units.val_one, one_smul]

/-- Twisting by a character trivial on wild inertia leaves every slope summand unchanged. -/
theorem slopeSummand_twist (hχ : ∀ h : H, f h ∈ localWildInertia K Ω → χ h = 1) (μ : ℝ) :
    slopeSummand f (FiniteRepresentation.twist χ A) μ = slopeSummand f A μ := by
  have hS : ∀ S : Subgroup (Ω ≃ₐ[K] Ω), S ≤ localWildInertia K Ω →
      ∀ h ∈ S.comap f, (FiniteRepresentation.twist χ A).representation h = A.representation h :=
    fun S hS h hh => twist_representation_eq_of_eq_one A χ (hχ h (hS hh))
  unfold slopeSummand
  split_ifs with h₀ hpos
  · exact fixedVectors_eq_of_eqOn (hS _ le_rfl)
  · rw [fixedVectors_eq_of_eqOn (hS _ (upperPlusRamificationGroup_le_localWildInertia hpos.le)),
      coinvariantsKer_eq_of_eqOn (hS _ (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hpos))]
    rfl
  · rfl

theorem slopeSupport_twist (hχ : ∀ h : H, f h ∈ localWildInertia K Ω → χ h = 1) :
    slopeSupport f (FiniteRepresentation.twist χ A) = slopeSupport f A := by
  ext μ
  simp only [slopeSupport, Set.mem_ofPred_eq, slopeSummand_twist f A χ hχ μ]
  rfl

theorem ladicSwan_twist (hχ : ∀ h : H, f h ∈ localWildInertia K Ω → χ h = 1) :
    ladicSwan f (FiniteRepresentation.twist χ A) = ladicSwan f A := by
  unfold ladicSwan
  congr 1
  funext μ
  rw [slopeSummand_twist f A χ hχ μ]
  rfl

end Twist

section Transport

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {K' : Type uK'} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']
  {Ω' : Type uΩ'} [Field Ω'] [Algebra K' Ω'] [IsSepClosure K' Ω']
  (τ₀ : K ≃+* K') (hv : ∀ a b : K, τ₀ a ≤ᵥ τ₀ b ↔ a ≤ᵥ b)
  (τ : Ω ≃+* Ω') (hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (τ₀ x))
  (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
  (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x))

include hv hτ hc in
theorem map_upperPlusRamificationGroup_of_semilinear (u : ℝ) :
    (upperPlusRamificationGroup K Ω u).map c.toMonoidHom = upperPlusRamificationGroup K' Ω' u :=
  map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear τ₀ hv τ hτ c hc (u < ·)

variable {H : Type uH} [Group H] (f' : H →* (Ω' ≃ₐ[K'] Ω')) {ℓ : ℕ} [Fact ℓ.Prime]
  (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)

include hv hτ hc in
/-- Transport of structure: the slope summands computed over `K` through `c⁻¹ ∘ f'` agree with
those computed over `K'` through `f'`. -/
theorem slopeSummand_comp_semilinear (μ : ℝ) :
    slopeSummand (c.symm.toMonoidHom.comp f') A μ = slopeSummand f' A μ := by
  have hW : (localWildInertia K Ω).comap (c.symm.toMonoidHom.comp f') =
      (localWildInertia K' Ω').comap f' := by
    rw [← Subgroup.comap_comap, ← Subgroup.map_equiv_eq_comap_symm',
      map_localWildInertia_of_semilinear τ₀ hv τ hτ c hc]
  have hP : (upperPlusRamificationGroup K Ω μ).comap (c.symm.toMonoidHom.comp f') =
      (upperPlusRamificationGroup K' Ω' μ).comap f' := by
    rw [← Subgroup.comap_comap, ← Subgroup.map_equiv_eq_comap_symm',
      map_upperPlusRamificationGroup_of_semilinear τ₀ hv τ hτ c hc]
  have hG : (localAbsoluteUpperRamificationGroup K Ω μ).comap (c.symm.toMonoidHom.comp f') =
      (localAbsoluteUpperRamificationGroup K' Ω' μ).comap f' := by
    rw [← Subgroup.comap_comap, ← Subgroup.map_equiv_eq_comap_symm',
      map_localAbsoluteUpperRamificationGroup_of_semilinear τ₀ hv τ hτ c hc]
  unfold slopeSummand
  rw [hW, hP, hG]

end Transport

/-- Laumon (2.1.2.4)–(2.1.2.5), Serre IV §3: twisting by a character trivial on wild inertia
and transport of structure along a valuation-preserving isomorphism preserve the slope
decomposition. -/
theorem unramifiedTwistSwan : UnramifiedTwistSwanStatement.{uK, uΩ, uK', uΩ', uH, uV} := by
  refine ⟨?_, ?_⟩
  · intro K _ _ _ _ Ω _ _ _ ℓ _ H _ f A χ hχ
    exact ⟨slopeSummand_twist f A χ hχ, slopeSupport_twist f A χ hχ, ladicSwan_twist f A χ hχ⟩
  · intro K _ _ _ _ Ω _ _ _ K' _ _ _ _ Ω' _ _ _ τ₀ τ hv hτ c hc ℓ _ H _ f' A μ
    exact slopeSummand_comp_semilinear τ₀ hv τ hτ c hc f' A μ

end Langlands.Henniart.Laumon
