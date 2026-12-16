import Langlands.AlgebraicGeometry.ComponentMonodromy

/-!
# Proof of the formal properties of component stabilizers and inertia
-/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

section

variable {Γ : Type v} [Group Γ] {C : Scheme.{u}} (ρ : Γ →* Aut C)

/-- The action of a product on the scheme applies the right factor first. -/
theorem aut_mul_hom (g h : Γ) :
    (ρ (g * h)).asIso.hom = (ρ h).asIso.hom ≫ (ρ g).asIso.hom := by
  rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

/-- The actions of an element and its inverse cancel as morphisms of schemes. -/
theorem aut_hom_inv_hom (g : Γ) :
    (ρ g).asIso.hom ≫ (ρ g⁻¹).asIso.hom = 𝟙 C := by
  rw [← aut_mul_hom, inv_mul_cancel, map_one, Aut.one_asIso, Iso.refl_hom]

/-- Conjugation by a component stabilizer element preserves the generators of inertia. -/
theorem conj_mem_inertiaGenerators {x : C} {w g : Γ} (hw : w ∈ componentStabilizer ρ x)
    (hg : g ∈ componentStabilizer ρ x ∧
      HasGeometricFixedPointIn (ρ g).asIso.hom (connectedComponent x)) :
    w * g * w⁻¹ ∈ componentStabilizer ρ x ∧
      HasGeometricFixedPointIn (ρ (w * g * w⁻¹)).asIso.hom (connectedComponent x) := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hw hg.1) (Subgroup.inv_mem _ hw), ?_⟩
  obtain ⟨Ω, _, _, p, hp, hrange⟩ := hg.2
  refine ⟨Ω, inferInstance, inferInstance, p ≫ (ρ w).asIso.hom, ?_, ?_⟩
  · rw [aut_mul_hom, aut_mul_hom, Category.assoc, reassoc_of% (aut_hom_inv_hom ρ w),
      reassoc_of% hp]
  · rintro _ ⟨z, rfl⟩
    have hz : p z ∈ connectedComponent x := hrange ⟨z, rfl⟩
    have h := aut_hom_mem_connectedComponent ρ (g := w) hz
    have hw' : (ρ w).asIso.hom x ∈ connectedComponent x := hw
    rw [← connectedComponent_eq hw'] at h
    simpa using h

end

/-- Component inertia is normal in the stabilizer. Both subgroups increase under an
equivariant morphism taking the marked point to its image. -/
theorem componentMonodromyStatement : ComponentMonodromyStatement.{u, v} := by
  intro Γ _
  refine ⟨fun C ρ x => ?_, fun C₀ C₁ ρ₀ ρ₁ f hf x₀ => ?_⟩
  · refine ⟨fun n hn w => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have key : ∀ i : Γ, i ∈ componentInertia ρ x →
        (w : Γ) * i * (w : Γ)⁻¹ ∈ componentInertia ρ x := by
      intro i hi
      induction hi using Subgroup.closure_induction with
      | mem g hg => exact Subgroup.subset_closure (conj_mem_inertiaGenerators ρ w.2 hg)
      | one => simp
      | mul a b _ _ ha hb =>
        have : (w : Γ) * (a * b) * (w : Γ)⁻¹ =
            ((w : Γ) * a * (w : Γ)⁻¹) * ((w : Γ) * b * (w : Γ)⁻¹) := by group
        rw [this]
        exact Subgroup.mul_mem _ ha hb
      | inv a _ ha =>
        have : (w : Γ) * a⁻¹ * (w : Γ)⁻¹ = ((w : Γ) * a * (w : Γ)⁻¹)⁻¹ := by group
        rw [this]
        exact Subgroup.inv_mem _ ha
    exact key _ hn
  · have hW : componentStabilizer ρ₀ x₀ ≤ componentStabilizer ρ₁ (f x₀) := by
      intro g hg
      have hg' : (ρ₀ g).asIso.hom x₀ ∈ connectedComponent x₀ := hg
      show (ρ₁ g).asIso.hom (f x₀) ∈ connectedComponent (f x₀)
      have hx : (ρ₁ g).asIso.hom (f x₀) = f ((ρ₀ g).asIso.hom x₀) :=
        congrArg (fun φ : C₀ ⟶ C₁ => φ x₀) (hf g).symm
      rw [hx]
      exact f.continuous.image_connectedComponent_subset x₀ ⟨_, hg', rfl⟩
    refine ⟨hW, (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨hW hg.1, ?_⟩⟩
    obtain ⟨Ω, _, _, p, hp, hrange⟩ := hg.2
    refine ⟨Ω, inferInstance, inferInstance, p ≫ f, ?_, ?_⟩
    · rw [Category.assoc, ← hf g, reassoc_of% hp]
    · rintro _ ⟨z, rfl⟩
      have hz : p z ∈ connectedComponent x₀ := hrange ⟨z, rfl⟩
      have := f.continuous.image_connectedComponent_subset x₀ ⟨_, hz, rfl⟩
      simpa using this

end Langlands.AlgebraicGeometry
