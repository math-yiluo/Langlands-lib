import Langlands.Endoscopy.Cover.PseudoFundamental
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Langlands.Group.UnitaryCharacterExtension

/-! # Functoriality of the pseudo-fundamental group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u v w z

/-- Dualizing an injection of discrete abelian groups gives a surjection. -/
theorem discreteDual_surjective {A : Type u} {B : Type v} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    (f : A →ₜ* B) (hf : Function.Injective f) : Function.Surjective (PontryaginDual.map f) := by
  intro χ
  let e : A ≃* f.toMonoidHom.range := MonoidHom.ofInjective (f := f.toMonoidHom) hf
  let θ := (χ : A →ₜ* Circle).toMonoidHom.comp e.symm.toMonoidHom
  obtain ⟨ψ, hψ⟩ := Langlands.Group.UnitaryCharacterExtension.exists_circle_extension _ θ
  let lifted : B →ₜ* Circle := ⟨ψ, continuous_of_discreteTopology⟩
  refine ⟨lifted, PontryaginDual.ext fun a => ?_⟩
  change ψ (e a) = χ a
  rw [hψ]
  change χ (e.symm (e a)) = _
  rw [e.symm_apply_apply]

section Cocycles
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N] {P : Type z} [AddCommGroup P]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} {υ : Representation ℤ Γ P}

/-- Compare cocycles by evaluation on the integral module. -/
theorem TwoCocycle.ext_eval {a b : TwoCocycle ρ}
    (h : ∀ p (m : M), eval ρ a p (.ofAdd m) = eval ρ b p (.ofAdd m)) : a = b := by
  apply (rep ρ).injective
  apply Subtype.ext
  exact funext fun p => MonoidHom.ext fun m => h p m.toAdd

theorem cocyclePull_injective (f : M →ₗ[ℤ] N) (hf : ∀ s m, f (ρ s m) = τ s (f m))
    (hs : Function.Surjective f) : Function.Injective (cocyclePull ρ τ f hf) := by
  intro a b h
  apply TwoCocycle.ext_eval
  intro p n
  obtain ⟨m, rfl⟩ := hs n
  exact congrArg (fun c => TwoCocycle.eval ρ c p (.ofAdd m)) h

private theorem dual_id (f : M →ₗ[ℤ] M) (hf : ∀ s m, f (ρ s m) = ρ s (f m))
    (h : f = LinearMap.id) :
    PontryaginDual.map (cocyclePull ρ ρ f hf) = ContinuousMonoidHom.id _ := by
  subst f
  exact ContinuousMonoidHom.ext fun χ => PontryaginDual.ext fun t => rfl

private theorem dual_comp (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (k : M →ₗ[ℤ] P)
    (hf : ∀ s m, f (ρ s m) = τ s (f m)) (hg : ∀ s n, g (τ s n) = υ s (g n))
    (hk : ∀ s m, k (ρ s m) = υ s (k m)) (h : g.comp f = k) :
    PontryaginDual.map (cocyclePull ρ υ k hk) =
      (PontryaginDual.map (cocyclePull τ υ g hg)).comp
        (PontryaginDual.map (cocyclePull ρ τ f hf)) := by
  subst k
  exact ContinuousMonoidHom.ext fun χ => PontryaginDual.ext fun t => rfl

end Cocycles

/-- Kaletha, Fact 2.1.2. -/
theorem pseudoFundamental : PseudoFundamentalStatement.{u} := by
  intro F K _ _ _ _ G hG
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply dual_id
    exact ((algebraicFundamentalGroupFunctor F K).1 G hG (chosenChoice F G hG)
      (chosenChoice F G hG)).trans
        ((algebraicFundamentalGroupComparison F K G hG).2.1 _)
  intro H hH f
  constructor
  · intro hs
    exact discreteDual_surjective _ (cocyclePull_injective _ _ hs)
  intro J hJ g
  apply dual_comp
  exact (algebraicFundamentalGroupFunctor F K).2 G H J hG hH hJ
    (chosenChoice F G hG) (chosenChoice F H hH) (chosenChoice F J hJ) f g

end Langlands.Endoscopy.Cover
