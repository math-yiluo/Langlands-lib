import Langlands.Geometry.EtaleTorsorSectionTrace
import WeilConjectures.SixFunctors.ProEtale.GaloisCoverTrace

/-!
# The deck action of a finite geometric torsor is a Galois action

For a finite geometric étale torsor `Q` under a group `Γ` over a scheme `X`, the inverse deck
transformations `a ↦ deck Q a⁻¹` form a Galois action on the total scheme over `X` in the sense of
`AlgebraicGeometry.ProEtale.IsGaloisAction`: any two morphisms `a b : T ⟶ Q.V.left` with the same
composite to `X` agree, on the members of an open cover of `T` indexed by `Γ`, up to a deck
transformation.
-/

universe u

set_option autoImplicit false

namespace Langlands.Geometry.EtaleTorsorTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.Shimura.Coefficients

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] (Q : Action X.Etale Γ)

/-- Deck transformations compose contravariantly: `deck a ≫ deck b = deck (b * a)`. -/
theorem deck_comp_deck (a b : Γ) : deck Q a ≫ deck Q b = deck Q (b * a) := by
  simp only [deck, map_mul, End.mul_asHom]
  rfl

/-- The inverse deck transformations compose covariantly. -/
theorem deck_inv_comp_deck_inv (a b : Γ) : deck Q a⁻¹ ≫ deck Q b⁻¹ = deck Q (a * b)⁻¹ := by
  rw [deck_comp_deck, mul_inv_rev]

/-- The inverse deck transformations commute with the projection. -/
theorem deck_inv_comp (a : Γ) : deck Q a⁻¹ ≫ Q.V.hom = Q.V.hom :=
  deck_comp Q a⁻¹

/-- **The deck action of a finite geometric torsor is Galois**: the graphs of the inverse deck
transformations cover `Y ×_X Y`, in the form of `AlgebraicGeometry.ProEtale.IsGaloisAction`. -/
theorem isGaloisAction_deck_inv (hQ : IsFiniteGeometricTorsor X Q) :
    ProEtale.IsGaloisAction Q.V.hom (fun a : Γ => deck Q a⁻¹) := by
  intro T a b hab
  have hc : ∀ i : Γ, b ≫ Q.V.hom = (a ≫ deck Q i⁻¹) ≫ Q.V.hom := fun i => by
    rw [Category.assoc, deck_inv_comp, hab]
  let h : Γ → (T ⟶ pullback Q.V.hom Q.V.hom) := fun i =>
    pullback.lift b (a ≫ deck Q i⁻¹) (hc i)
  refine ⟨fun i => h i ⁻¹ᵁ (pullback.diagonal Q.V.hom).opensRange, ?_, ?_⟩
  · intro x
    let Ω := SeparableClosure (T.residueField x)
    let p : Spec (.of Ω) ⟶ T :=
      (Scheme.SpecToEquivOfField Ω T).symm
        ⟨x, CommRingCat.ofHom (algebraMap (T.residueField x) Ω)⟩
    have hp : p default = x := by simp [p]
    have hab' : (p ≫ a) ≫ Q.V.hom = (p ≫ b) ≫ Q.V.hom := by
      rw [Category.assoc, Category.assoc, hab]
    obtain ⟨γ, hγ, -⟩ := hQ.2.2.2 Ω (p ≫ a) (p ≫ b) hab'
    refine ⟨γ⁻¹, ?_⟩
    have hpe : p ≫ h γ⁻¹ = p ≫ b ≫ pullback.diagonal Q.V.hom := by
      apply pullback.hom_ext
      · simp [h]
      · simp only [h, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id,
          inv_inv]
        simpa only [Category.assoc] using hγ
    change h γ⁻¹ x ∈ (pullback.diagonal Q.V.hom).opensRange
    rw [Scheme.Hom.mem_opensRange]
    refine ⟨b (p default), ?_⟩
    have h₀ := congrArg (fun f : Spec (.of Ω) ⟶ pullback Q.V.hom Q.V.hom => f default) hpe
    simp only [Scheme.Hom.comp_apply] at h₀
    exact h₀.symm.trans (congrArg (fun y => h γ⁻¹ y) hp)
  · intro i
    let U := h i ⁻¹ᵁ (pullback.diagonal Q.V.hom).opensRange
    have hU : Set.range (U.ι ≫ h i) ⊆ Set.range (pullback.diagonal Q.V.hom) := by
      rintro _ ⟨y, rfl⟩
      have hy : (U.ι y) ∈ U := y.2
      obtain ⟨z, hz⟩ := hy
      exact ⟨z, by rw [hz, Scheme.Hom.comp_apply]⟩
    let s := IsOpenImmersion.lift (pullback.diagonal Q.V.hom) (U.ι ≫ h i) hU
    have hs := IsOpenImmersion.lift_fac (pullback.diagonal Q.V.hom) (U.ι ≫ h i) hU
    have h₁ := congrArg (· ≫ pullback.fst Q.V.hom Q.V.hom) hs
    have h₂ := congrArg (· ≫ pullback.snd Q.V.hom Q.V.hom) hs
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      h, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    exact h₁.symm.trans h₂

end Langlands.Geometry.EtaleTorsorTrace
