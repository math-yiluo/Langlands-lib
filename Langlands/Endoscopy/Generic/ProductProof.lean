import Langlands.Endoscopy.Generic.Product

/-! # Whittaker functionals and strong genericity for external tensor products -/

namespace Langlands.Endoscopy.Generic

open scoped TensorProduct
open MixedProductTensor

universe g h v w i j s t

private theorem nontrivial_dual_iff {V : Type v} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ (Module.Dual ℂ V)) :
    Nontrivial P ↔ ∃ f ∈ P, ∃ x, f x ≠ 0 := by
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  simp only [ne_eq, LinearMap.ext_iff, LinearMap.zero_apply, not_forall]

/-- The product admits a nonzero equivariant functional for the product character
exactly when each factor admits one for its own character. -/
theorem nontrivial_functionals_external_iff {G : Type g} {H : Type h} [Group G] [Group H]
    {U : Subgroup G} {N : Subgroup H} (χ : U →* ℂˣ) (ψ : N →* ℂˣ)
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (σ : Representation ℂ H W) :
    Nontrivial (Whittaker.functionals (U.prod N) (prodCharacter χ ψ) (external π σ)) ↔
      Nontrivial (Whittaker.functionals U χ π) ∧ Nontrivial (Whittaker.functionals N ψ σ) := by
  rw [nontrivial_dual_iff, nontrivial_dual_iff, nontrivial_dual_iff]
  constructor
  · rintro ⟨F, hF, z, hz⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, F (x ⊗ₜ[ℂ] y) ≠ 0 := by
      by_contra! h
      have hzero : F = 0 := TensorProduct.ext' h
      exact hz (LinearMap.congr_fun hzero z)
    have equiv (u : U) (n : N) (a : V) (b : W) :
        F (π u.val a ⊗ₜ[ℂ] σ n.val b) = (↑(χ u * ψ n) : ℂ) * F (a ⊗ₜ[ℂ] b) :=
      hF ⟨(u.val, n.val), u.property, n.property⟩ (a ⊗ₜ[ℂ] b)
    refine ⟨⟨(TensorProduct.curry F).flip y, ?_, x, hxy⟩,
      ⟨TensorProduct.curry F x, ?_, y, hxy⟩⟩
    · intro u a
      simpa only [LinearMap.flip_apply, TensorProduct.curry_apply, Subgroup.coe_one, map_one,
        Module.End.one_apply, mul_one] using equiv u 1 a y
    · intro n b
      simpa only [TensorProduct.curry_apply, Subgroup.coe_one, map_one, Module.End.one_apply,
        one_mul] using equiv 1 n x b
  · rintro ⟨⟨f, hf, x, hx⟩, ⟨k, hk, y, hy⟩⟩
    refine ⟨TensorProduct.lift (f.smulRight k), ?_, x ⊗ₜ[ℂ] y, mul_ne_zero hx hy⟩
    intro p z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
    | tmul a b =>
      let u : U := ⟨p.val.1, p.property.1⟩
      let n : N := ⟨p.val.2, p.property.2⟩
      change f (π u.val a) * k (σ n.val b) = (↑(χ u * ψ n) : ℂ) * (f a * k b)
      rw [hf u a, hk n b, Units.val_mul, mul_mul_mul_comm]

/-- The unique generic member of a product packet is the pair of generic members,
and its pairing is identically one. -/
theorem productStrong : ProductStrongStatement.{g,h,v,w,i,j,s,t} := by
  intro G H _ _ U N χ ψ
  constructor
  · intro V W _ _ _ _ π σ
    exact nontrivial_functionals_external_iff χ ψ π σ
  · intro I J S T V W _ _ _ _ π σ c d hπ hσ
    obtain ⟨a, ha, ua, ca⟩ := hπ
    obtain ⟨b, hb, ub, db⟩ := hσ
    refine ⟨(a, b), (nontrivial_functionals_external_iff χ ψ (π a) (σ b)).mpr ⟨ha, hb⟩, ?_, ?_⟩
    · rintro ⟨a', b'⟩ h
      obtain ⟨ha', hb'⟩ := (nontrivial_functionals_external_iff χ ψ (π a') (σ b')).mp h
      exact Prod.ext (ua a' ha') (ub b' hb')
    · rintro ⟨s, t⟩
      change c a s * d b t = 1
      rw [ca s, db t, one_mul]

end Langlands.Endoscopy.Generic
