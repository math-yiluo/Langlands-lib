import Langlands.Endoscopy.Weighted.ToralCentralizersProof

/-! # Toral chart monodromy over a finite extension -/

noncomputable section
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

variable (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)

/-- Restriction to the lower absolute Galois group in a chosen identification
of the separable closures. -/
def scalarRestriction : Gal(L/E) →* Gal(Ω/F) :=
  j.autCongr.symm.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F)

theorem scalarRestriction_apply (τ : Gal(L/E)) (x : Ω) :
    j (scalarRestriction j τ x) = τ (j x) :=
  j.apply_symm_apply _

/-- Raising to the extension degree gives an automorphism fixing the upper base. -/
theorem scalarRestriction_pow [FiniteDimensional F E] [IsGalois F E] (σ : Gal(Ω/F)) :
    ∃ τ, scalarRestriction j τ = σ ^ Module.finrank F E := by
  let g := j.autCongr (σ ^ Module.finrank F E)
  have h : g.restrictNormal E = 1 := by
    change AlgEquiv.restrictNormalHom E (j.autCongr (σ ^ Module.finrank F E)) = 1
    rw [map_pow, map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have he (x : E) : g.toRingEquiv (algebraMap E L x) = algebraMap E L x := by
    change g (algebraMap E L x) = _
    rw [← g.restrictNormal_commutes, h, AlgEquiv.one_apply]
  exact ⟨AlgEquiv.ofRingEquiv he, j.autCongr.symm_apply_apply _⟩

namespace ToralChart

variable {D : BasedDatum} {Γ : Type v} [Group Γ]
  {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {π : Gal(SeparableClosure F/F) →* Γ} {π' : Gal(SeparableClosure E/E) →* Γ}
  {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure E)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of E))}
  {e : D.X ≃ₗ[ℤ] geometricCharacters T} {d : D.X ≃ₗ[ℤ] geometricCharacters U}

/-- Integral character monodromy in chart coordinates. -/
def latticeRepresentation (e : D.X ≃ₗ[ℤ] geometricCharacters T) :
    Gal(Ω/F) →* Module.End ℤ D.X where
  toFun := latticeAction e
  map_one' := by
    ext x
    simp [latticeAction]
  map_mul' σ τ := by
    ext x
    simp [latticeAction]

/-- The quotient order removes the based action. The remaining action is in
the Weyl group, hence killed by its order. -/
theorem period (h : ToralChart S ρ π X e) (σ : Gal(Ω/F)) :
    latticeRepresentation e σ ^ (Nat.card Γ * Nat.card D.datum.weylGroup) = 1 := by
  have hπ : π (σ ^ Nat.card Γ) = 1 := by rw [map_pow, pow_card_eq_one']
  obtain ⟨a, ha, he⟩ := (h (σ ^ Nat.card Γ)).1
  rw [hπ, map_one] at he
  have hm : a ∈ ((RootPairing.Equiv.weightHom D.datum).domRestrict D.datum.weylGroup).range := by
    rw [RootPairing.range_weylGroup_weightHom]
    exact Subgroup.closure_mono (Set.image_subset_range _ _) ha
  have hp : a ^ Nat.card D.datum.weylGroup = 1 := by
    obtain ⟨w, rfl⟩ := hm
    rw [← map_pow, pow_card_eq_one', map_one]
  let r : (D.X ≃ₗ[ℤ] D.X) →* Module.End ℤ D.X :=
    { toFun := fun b => b.toLinearMap, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hr : latticeRepresentation e (σ ^ Nat.card Γ) = r a := by
    change latticeAction e _ = _
    rw [he]
    rfl
  rw [pow_mul, ← map_pow, hr, ← map_pow, hp, map_one]

/-- Regularity identifies the two actions after restriction. -/
theorem scalar_action (hX : ToralRegular X)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (hπ : ∀ τ, π (scalarRestriction j τ) = π' τ)
    (hY : ∀ x, j (X x) = Y x) (he : ToralChart S ρ π X e) (hd : ToralChart S ρ π' Y d)
    (τ : Gal(L/E)) : latticeAction e (scalarRestriction j τ) = latticeAction d τ := by
  obtain ⟨⟨a, ha, h₁⟩, h⟩ := he (scalarRestriction j τ)
  obtain ⟨⟨b, hb, h₂⟩, k⟩ := hd τ
  rw [hπ] at h₁
  have eq : a = b := by
    apply mul_inv_eq_one.mp
    apply toralRegular_free X hX hW _ (mul_mem ha (inv_mem hb))
    intro x
    obtain ⟨y, rfl⟩ := (b * (ρ (π' τ)).weightEquiv).surjective x
    rw [← LinearEquiv.mul_apply, ← mul_assoc, mul_assoc a b⁻¹ b, inv_mul_cancel, mul_one]
    rw [h₁] at h
    rw [h₂] at k
    apply j.injective
    refine (congrArg j (h y)).trans ?_
    rw [scalarRestriction_apply, hY, hY]
    exact (k y).symm
  rw [h₁, h₂, eq]

/-- The image on characters is unchanged when the degree is one modulo
the product of the quotient and Weyl orders. -/
theorem scalar_range [FiniteDimensional F E] [IsGalois F E]
    (hX : ToralRegular X) (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (hπ : ∀ τ, π (scalarRestriction j τ) = π' τ)
    (hY : ∀ x, j (X x) = Y x) (he : ToralChart S ρ π X e) (hd : ToralChart S ρ π' Y d)
    (hn : Module.finrank F E ≡ 1 [MOD Nat.card Γ * Nat.card D.datum.weylGroup]) :
    Set.range (latticeAction e) = Set.range (latticeAction d) := by
  have h := scalar_action j hX hW hπ hY he hd
  apply Set.Subset.antisymm
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨τ, ht⟩ := scalarRestriction_pow j σ
    refine ⟨τ, ?_⟩
    rw [← h, ht]
    change latticeRepresentation e (σ ^ Module.finrank F E) = latticeRepresentation e σ
    rw [map_pow, pow_eq_pow_of_modEq hn (he.period σ), pow_one]
  · rintro _ ⟨τ, rfl⟩
    exact ⟨_, h τ⟩

end ToralChart
end Langlands.Endoscopy.Weighted
