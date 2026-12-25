import Langlands.Endoscopy.Cover.HyperCocycle
import Langlands.Endoscopy.Cover.PseudoFundamentalProof

/-! # Character comparison for the larger compact kernel -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w r

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : Representation.IntertwiningMap τ ρ)

/-- The boundary subgroup accounts for exactly the ambiguity in the cochain. -/
theorem hyperClass_eq (p q : HyperCocycle f) :
    hyperClass f p = hyperClass f q ↔ SameHyperClass f p q := by
  change (↑p : HyperClass f) = ↑q ↔ _
  rw [QuotientGroup.eq]
  change (HyperCocycle.fst f (p⁻¹ * q) = 1 ∧ ∃ a : DualPoints N,
    ∀ σ, HyperCocycle.snd f (p⁻¹ * q) σ = a * dualAct τ σ a⁻¹) ↔ _
  simp only [map_mul, map_inv, inv_mul_eq_one, Pi.mul_apply, Pi.inv_apply, SameHyperClass]

/-- Compactness, the class criterion, and the comparison with central cocycles. -/
theorem hyperCocycle : HyperCocycleStatement.{u,v,w,r} := by
  intro Γ _ _ M _ N _ ρ τ f
  refine ⟨inferInstance, inferInstance, inferInstance, hyperClass_eq f, ?_, ?_⟩
  · intro n p q hp hq he
    apply ContinuousMonoidHom.ext
    intro χ
    apply Subtype.ext
    change Circle.toUnits (χ (hyperClass f p)) = Circle.toUnits (χ (hyperClass f q))
    rw [(hyperClass_eq f p q).mpr he]
  intro L _ υ g h hs
  have hi : Function.Injective (centralPair f g h) := by
    intro a b hab
    apply cocyclePull_injective g.toLinearMap g.isIntertwining hs
    exact congrArg (HyperCocycle.fst f) hab
  refine ⟨hi, discreteDual_surjective _ hi, ?_⟩
  apply ContinuousMonoidHom.ext
  intro χ
  exact PontryaginDual.ext fun _ => rfl

end Langlands.Endoscopy.Cover
