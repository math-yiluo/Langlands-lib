import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # Change of coefficients along a homomorphism with an equivariant section -/

namespace Langlands.Endoscopy.LocalDuality

open TwistedConjugacy StableOrbit

universe u v w

variable {Γ : Type u} {G : Type v} {H : Type w} [Group Γ] [TopologicalSpace Γ] [Group G]
  [Group H] [MulDistribMulAction Γ G] [MulDistribMulAction Γ H]

/-- An equivariant section of an equivariant homomorphism makes the induced map on locally
constant first cohomology surjective. -/
theorem mapContinuousH1_surjective_of_section (f : G →* H)
    (hf : ∀ (σ : Γ) (g : G), f (σ • g) = σ • f g) (s : H →* G)
    (hs : ∀ (σ : Γ) (h : H), s (σ • h) = σ • s h) (hfs : ∀ h, f (s h) = h) :
    Function.Surjective (mapContinuousH1 f hf : LocallyConstantH1 Γ G → LocallyConstantH1 Γ H) := by
  rintro ⟨c, z, hz, rfl⟩
  refine ⟨⟨Quotient.mk _ (mapCocycle s hs z), mapCocycle s hs z, hz.comp s, rfl⟩, ?_⟩
  apply Subtype.ext
  change Quotient.mk _ (mapCocycle f hf (mapCocycle s hs z)) = Quotient.mk _ z
  congr 1
  apply Subtype.ext
  funext σ
  exact hfs _

private theorem mul_comm_aux {G : Type v} [Group G] (A B C D : G) (h : B * C * A = A * (B * C)) :
    A * B * (C * D) = B * C * (A * D) := by
  rw [← mul_assoc, mul_assoc A B C, ← h, mul_assoc (B * C) A D]

/-- If `f` has an equivariant section `s`, its kernel is central, and every locally constant
cocycle with values in the kernel is a coboundary of an element of the kernel, then every
locally constant cocycle `z` is cohomologous to `s ∘ f ∘ z`. -/
theorem mk_eq_mk_mapCocycle_section (f : G →* H)
    (hf : ∀ (σ : Γ) (g : G), f (σ • g) = σ • f g) (s : H →* G)
    (hs : ∀ (σ : Γ) (h : H), s (σ • h) = σ • s h) (hfs : ∀ h, f (s h) = h)
    (hcent : ∀ x, f x = 1 → ∀ y, x * y = y * x)
    (hvan : ∀ u : Cocycle Γ G, IsLocallyConstant u.val → (∀ σ, f (u.val σ) = 1) →
      ∃ b, f b = 1 ∧ ∀ σ, u.val σ = b⁻¹ * σ • b)
    (z : Cocycle Γ G) (hz : IsLocallyConstant z.val) :
    (Quotient.mk _ z : H1 Γ G) = Quotient.mk _ (mapCocycle s hs (mapCocycle f hf z)) := by
  have hker (g : G) : f ((s (f g))⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, hfs, inv_mul_cancel]
  let u : Cocycle Γ G := ⟨fun σ => (s (f (z.val σ)))⁻¹ * z.val σ, fun σ τ => by
    have hc := hcent _ (hker (z.val σ)) (σ • s (f (z.val τ)))⁻¹
    simp only [z.property, map_mul, hf, hs, smul_mul', smul_inv', mul_inv_rev]
    exact mul_comm_aux _ _ _ _ hc⟩
  obtain ⟨b, hb, hu⟩ := hvan u (hz.comp fun g => (s (f g))⁻¹ * g) fun σ => hker _
  refine Quotient.sound ⟨b⁻¹, fun σ => ?_⟩
  change s (f (z.val σ)) = b⁻¹⁻¹ * z.val σ * σ • b⁻¹
  have hz' : z.val σ = s (f (z.val σ)) * (b⁻¹ * σ • b) := by
    rw [← hu σ]
    change z.val σ = s (f (z.val σ)) * ((s (f (z.val σ)))⁻¹ * z.val σ)
    group
  rw [smul_inv', inv_inv]
  have hbc := hcent b hb (s (f (z.val σ)))
  calc s (f (z.val σ)) = (b * s (f (z.val σ))) * b⁻¹ := by rw [hbc]; group
    _ = b * (s (f (z.val σ)) * (b⁻¹ * σ • b)) * (σ • b)⁻¹ := by group
    _ = b * z.val σ * (σ • b)⁻¹ := by rw [← hz']

/-- Under the hypotheses of `mk_eq_mk_mapCocycle_section`, the induced map on locally constant
first cohomology is injective. -/
theorem mapContinuousH1_injective_of_section (f : G →* H)
    (hf : ∀ (σ : Γ) (g : G), f (σ • g) = σ • f g) (s : H →* G)
    (hs : ∀ (σ : Γ) (h : H), s (σ • h) = σ • s h) (hfs : ∀ h, f (s h) = h)
    (hcent : ∀ x, f x = 1 → ∀ y, x * y = y * x)
    (hvan : ∀ u : Cocycle Γ G, IsLocallyConstant u.val → (∀ σ, f (u.val σ) = 1) →
      ∃ b, f b = 1 ∧ ∀ σ, u.val σ = b⁻¹ * σ • b) :
    Function.Injective (mapContinuousH1 f hf : LocallyConstantH1 Γ G → LocallyConstantH1 Γ H) := by
  rintro ⟨c₁, z₁, hz₁, rfl⟩ ⟨c₂, z₂, hz₂, rfl⟩ h
  apply Subtype.ext
  change Quotient.mk _ z₁ = Quotient.mk _ z₂
  rw [mk_eq_mk_mapCocycle_section f hf s hs hfs hcent hvan z₁ hz₁,
    mk_eq_mk_mapCocycle_section f hf s hs hfs hcent hvan z₂ hz₂]
  exact congrArg (mapH1 s hs) (congrArg Subtype.val h)

end Langlands.Endoscopy.LocalDuality
