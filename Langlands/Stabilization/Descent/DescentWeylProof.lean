import Langlands.Stabilization.Descent.DescentWeyl

/-! # Factorization of the common Galois action of MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Field GroupScheme StableParameters

/-- The full action determines a unique Weyl cocycle and based factor.
The cocycle and the prescribed torus coordinate form a stable pair. -/
theorem descentWeyl : DescentWeylStatement := by
  intro F _ _ C k _ G _ p δ A hδ μ hμ
  let B := p.basedRootDatumProjection
  have hw (g : p.rootDatum.Aut) : g * (B g).val⁻¹ ∈ p.rootDatum.weylGroup := by
    simpa only [mul_inv_rev, inv_inv] using
      p.rootDatum.weylGroup.inv_mem (p.basedRootDatumProjection_correction g)
  let factor := fun g => A.ι.symm ⟨_, hw g⟩
  let ω := factor ∘ δ
  have hf (σ : absoluteGaloisGroup F) : (A.ι (ω σ)).val = δ σ * (B (δ σ)).val⁻¹ := by
    dsimp only [ω, Function.comp_apply, factor]
    rw [MulEquiv.apply_symm_apply]
  have hmul (σ : absoluteGaloisGroup F) : (A.ι (ω σ)).val * (B (δ σ)).val = δ σ := by
    rw [hf, inv_mul_cancel_right]
  have hcross (σ τ : absoluteGaloisGroup F) : ω (σ * τ) = ω σ * C.gal σ (ω τ) := by
    apply A.ι.injective
    apply Subtype.ext
    rw [map_mul, Subgroup.coe_mul, A.gal, hf, hf, hf, map_mul δ, map_mul B, Subgroup.coe_mul,
      mul_inv_rev]
    simp only [B, mul_assoc, inv_mul_cancel_left]
  have hfix (σ : absoluteGaloisGroup F) : C.act (ω σ) (C.base σ μ) = μ := by
    have h := hμ σ
    rw [← hmul σ, A.weyl, A.based] at h
    exact h
  refine ⟨⟨μ, ω, hδ.comp factor, hcross, hfix⟩, rfl, hmul, ?_, ?_⟩
  · intro σ
    change ω σ = 1 ↔ δ σ ∈ p.basedRootDatumAut
    constructor
    · intro h
      have he := hmul σ
      rw [h, map_one, Subgroup.coe_one, one_mul] at he
      exact he ▸ (B (δ σ)).property
    · intro h
      have he : (B (δ σ)).val = δ σ :=
        congrArg Subtype.val (p.basedRootDatumProjection_of_based ⟨δ σ, h⟩)
      apply A.ι.injective
      apply Subtype.ext
      rw [hf, he, mul_inv_cancel, map_one, Subgroup.coe_one]
  · intro ω' b h
    have hb (σ : absoluteGaloisGroup F) : b σ = B (δ σ) := by
      have hw' : B (A.ι (ω' σ)).val = 1 :=
        (p.basedRootDatumProjection_eq_one_iff _).mpr (A.ι (ω' σ)).property
      rw [← h σ, map_mul B, hw', one_mul]
      exact (p.basedRootDatumProjection_of_based _).symm
    refine ⟨funext fun σ => ?_, funext hb⟩
    apply A.ι.injective
    apply Subtype.ext
    apply mul_right_cancel (b := (B (δ σ)).val)
    change (A.ι (ω' σ)).val * (B (δ σ)).val = (A.ι (ω σ)).val * (B (δ σ)).val
    rw [hmul, ← hb, h]

end Langlands.Stabilization.Descent
