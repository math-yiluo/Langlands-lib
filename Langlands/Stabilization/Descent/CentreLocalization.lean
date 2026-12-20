import Langlands.Stabilization.Coefficient.Centre

/-! # The localization kernel of a dual centre and its maximal torus -/

noncomputable section

namespace Langlands.Stabilization.Descent

open CategoryTheory Coefficient ProfiniteCohomology

/-- The map on complex points dual to the equivariant character map `p`. -/
def dualCharacterMap {F X M : Type} [Field F] [AddCommGroup X] [AddCommGroup M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
    (σ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (p : X →ₗ[ℤ] M) (hp : ∀ g x, p (ρ g x) = σ g (p x)) :
    centreRep σ ⟶ centreRep ρ :=
  Rep.ofHom ⟨{ toFun := fun l => (l : M →ₗ[ℤ] Additive ℂˣ).comp p
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }, fun g => by
    refine LinearMap.ext fun l => LinearMap.ext fun x => ?_
    change (l : M →ₗ[ℤ] Additive ℂˣ) (σ g⁻¹ (p x)) = l (p (ρ g⁻¹ x))
    rw [hp]⟩

/-- MW VI.6.1 in character modules. The kernel of the restriction to the centre
has a permuted basis, the simple roots of the pinned dual group. -/
def CentreLocalizationStatement : Prop :=
  ∀ {F X M : Type} [Field F] [NumberField F] [AddCommGroup X] [AddCommGroup M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
    (σ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (hσ : IsOpen (σ.ker : Set Gal(AlgebraicClosure F/F)))
    (p : X →ₗ[ℤ] M) (hp : ∀ g x, p (ρ g x) = σ g (p x)),
    Function.Surjective p →
    ∀ {ι : Type} [Finite ι] (b : Module.Basis ι ℤ (LinearMap.ker p)),
    (∀ g i, ∃ j, ρ g (b i) = (b j : X)) →
    letI := centreRep_smooth ρ hρ
    letI := centreRep_smooth σ hσ
    ∃ e : kerOne σ hσ ≃+ kerOne ρ hρ,
      ∀ x, (e x).val = coeffMap (dualCharacterMap ρ σ p hp) 1 x.val

end Langlands.Stabilization.Descent
