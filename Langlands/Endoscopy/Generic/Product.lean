import Langlands.Endoscopy.Generic.Strong
import Langlands.Representation.Mirabolic.MixedProducts

/-! # Generic members of a product of smooth packets -/

namespace Langlands.Endoscopy.Generic

universe g h v w i j s t

/-- The product character on the product of two unipotent subgroups. -/
def prodCharacter {G : Type g} {H : Type h} [Group G] [Group H]
    {U : Subgroup G} {N : Subgroup H} (χ : U →* ℂˣ) (ψ : N →* ℂˣ) :
    U.prod N →* ℂˣ where
  toFun x := χ ⟨x.val.1, x.property.1⟩ * ψ ⟨x.val.2, x.property.2⟩
  map_one' := by
    change χ 1 * ψ 1 = 1
    simp
  map_mul' x y := by
    let u : U := ⟨x.val.1, x.property.1⟩
    let n : N := ⟨x.val.2, x.property.2⟩
    let u' : U := ⟨y.val.1, y.property.1⟩
    let n' : N := ⟨y.val.2, y.property.2⟩
    change χ (u * u') * ψ (n * n') = χ u * ψ n * (χ u' * ψ n')
    rw [map_mul, map_mul, mul_mul_mul_comm]

/-- Genericity for external tensor products, and the corresponding strong
generic member property for product packets with product pairing. -/
def ProductStrongStatement : Prop :=
  ∀ {G : Type g} {H : Type h} [Group G] [Group H]
    (U : Subgroup G) (N : Subgroup H) (χ : U →* ℂˣ) (ψ : N →* ℂˣ),
  (∀ {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ G V) (σ : Representation ℂ H W),
    Nontrivial (Whittaker.functionals (U.prod N) (prodCharacter χ ψ)
        (MixedProductTensor.external π σ)) ↔
      Nontrivial (Whittaker.functionals U χ π) ∧
        Nontrivial (Whittaker.functionals N ψ σ)) ∧
  (∀ {I : Type i} {J : Type j} {S : Type s} {T : Type t}
      {V : I → Type v} {W : J → Type w}
      [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
      [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
      (π : ∀ a, Representation ℂ G (V a)) (σ : ∀ b, Representation ℂ H (W b))
      (c : I → S → ℂ) (d : J → T → ℂ),
    SmoothStrong U χ π c → SmoothStrong N ψ σ d →
      SmoothStrong (U.prod N) (prodCharacter χ ψ)
        (fun p : I × J => MixedProductTensor.external (π p.1) (σ p.2))
        (fun p (x : S × T) => c p.1 x.1 * d p.2 x.2))

end Langlands.Endoscopy.Generic
