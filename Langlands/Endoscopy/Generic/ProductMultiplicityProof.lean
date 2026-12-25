import Langlands.Endoscopy.Generic.ProductMultiplicity
import Langlands.Endoscopy.Generic.ProductProof

/-! # Slicing a Whittaker functional on a tensor product -/

namespace Langlands.Endoscopy.Generic
open Whittaker MixedProductTensor
open scoped TensorProduct

universe g h v w i j

private theorem external_line {G : Type g} {H : Type h} [Group G] [Group H]
    {U : Subgroup G} {N : Subgroup H} (χ : U →* ℂˣ) (ψ : N →* ℂˣ)
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (σ : Representation ℂ H W)
    (hp : ∀ Ω ℓ : functionals U χ π, Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω)
    (hn : ∀ Ω ℓ : functionals N ψ σ, Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω)
    (Ω ℓ : functionals (U.prod N) (prodCharacter χ ψ) (external π σ))
    (hΩ : Ω.val ≠ 0) : ∃ b : ℂ, ℓ = b • Ω := by
  let P := functionals (U.prod N) (prodCharacter χ ψ) (external π σ)
  have equiv (f : P) (u : U) (n : N) (a : V) (b : W) :
      f.val (π u.val a ⊗ₜ[ℂ] σ n.val b) = (↑(χ u * ψ n) : ℂ) * f.val (a ⊗ₜ[ℂ] b) :=
    f.property ⟨(u.val, n.val), u.property, n.property⟩ (a ⊗ₜ[ℂ] b)
  let left (f : P) (b : W) : functionals U χ π :=
    ⟨(TensorProduct.curry f.val).flip b, fun u a => by
      simpa only [LinearMap.flip_apply, TensorProduct.curry_apply, Subgroup.coe_one, map_one,
        Module.End.one_apply, mul_one] using equiv f u 1 a b⟩
  let right (f : P) (a : V) : functionals N ψ σ :=
    ⟨TensorProduct.curry f.val a, fun n b => by
      simpa only [TensorProduct.curry_apply, Subgroup.coe_one, map_one, Module.End.one_apply,
        one_mul] using equiv f 1 n a b⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, Ω.val (x ⊗ₜ[ℂ] y) ≠ 0 := by
    by_contra! h
    exact hΩ (TensorProduct.ext' h)
  have hx : (right Ω x).val ≠ 0 := fun h => hxy (LinearMap.congr_fun h y)
  have hy : (left Ω y).val ≠ 0 := fun h => hxy (LinearMap.congr_fun h x)
  obtain ⟨c, hc⟩ := hn _ (right ℓ x) hx
  refine ⟨c, sub_eq_zero.mp ?_⟩
  let δ : P := ℓ - c • Ω
  have zero (b : W) : δ.val (x ⊗ₜ[ℂ] b) = 0 :=
    sub_eq_zero.mpr (LinearMap.congr_fun (congrArg Subtype.val hc) b)
  change δ = 0
  apply Subtype.ext
  apply TensorProduct.ext'
  intro a b
  obtain ⟨d, hd⟩ := hp _ (left δ b) hy
  have eq (v : V) : δ.val (v ⊗ₜ[ℂ] b) = d * Ω.val (v ⊗ₜ[ℂ] y) :=
    LinearMap.congr_fun (congrArg Subtype.val hd) v
  have h := zero b
  rw [eq] at h
  change δ.val (a ⊗ₜ[ℂ] b) = 0
  exact (eq a).trans (by rw [(mul_eq_zero.mp h).resolve_right hxy, zero_mul])

/-- Both the dimension bound and uniqueness of the generic index pass to the product. -/
theorem productMultiplicity : ProductMultiplicityStatement.{g,h,v,w,i,j} := by
  rintro G H _ _ U N χ ψ I J V W _ _ _ _ π σ ⟨hp, a, ha, ua⟩ ⟨hn, b, hb, ub⟩
  refine ⟨fun p => external_line χ ψ _ _ (hp p.1) (hn p.2), (a,b),
    (nontrivial_functionals_external_iff χ ψ (π a) (σ b)).mpr ⟨ha, hb⟩, ?_⟩
  intro p h
  obtain ⟨hu, hv⟩ := (nontrivial_functionals_external_iff χ ψ (π p.1) (σ p.2)).mp h
  exact Prod.ext (ua _ hu) (ub _ hv)

end Langlands.Endoscopy.Generic
