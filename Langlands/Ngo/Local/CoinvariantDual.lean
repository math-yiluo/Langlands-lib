import Mathlib.RepresentationTheory.Coinvariants
import Langlands.GroupScheme.Torus.DiagonalizableFaithfullyFlat

/-! # Diagonalizable groups attached to integral inertia coinvariants -/

noncomputable section

namespace Langlands.Ngo.Local

open CategoryTheory AlgebraicGeometry Representation Multiplicative
open Langlands.GroupScheme.Diagonalizable

universe u v w

variable {I : Type u} [Group I] {M : Type v} [AddCommGroup M]
    (ρ : Representation ℤ I M) (R : Type w) [CommRing R]

/-- Fixed points of the dual group on a test ring, expressed in character coordinates. -/
def fixedDualPoints : Subgroup (Multiplicative M →* Rˣ) where
  carrier := {κ | ∀ (σ : I) (m : M), κ (ofAdd (ρ σ m)) = κ (ofAdd m)}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {κ η} h k σ m => by simp only [MonoidHom.mul_apply, h σ m, k σ m]
  inv_mem' := fun {κ} h σ m => by simp only [MonoidHom.inv_apply, h σ m]

/-- Precomposition with the integral quotient, with inverse given by descent. -/
def coinvariantDualEquiv :
    (Multiplicative (Coinvariants ρ) →* Rˣ) ≃* fixedDualPoints ρ R where
  toFun κ := ⟨κ.comp (Coinvariants.mk ρ).toAddMonoidHom.toMultiplicative, fun σ m => by
    change κ (ofAdd (Coinvariants.mk ρ (ρ σ m))) = κ (ofAdd (Coinvariants.mk ρ m))
    rw [Coinvariants.mk_self_apply]⟩
  invFun κ := AddMonoidHom.toMultiplicativeLeft (Coinvariants.lift ρ
    (MonoidHom.toAdditiveRight κ.val).toIntLinearMap (fun σ => by
      apply LinearMap.ext
      intro m
      exact congrArg Additive.ofMul (κ.property σ m))).toAddMonoidHom
  left_inv κ := by
    apply MonoidHom.ext
    intro m
    obtain ⟨n, hn⟩ := Coinvariants.mk_surjective ρ m.toAdd
    have hm : m = ofAdd (Coinvariants.mk ρ n) := congrArg ofAdd hn.symm
    rw [hm]
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The closed subgroup cut out by all fixed-point equations on the diagonalizable
scheme is the dual of the coinvariant quotient. The immersion is natural for
intertwiners and for the action of an ambient group normalizing inertia. -/
def CoinvariantDualStatement : Prop :=
  ∀ {I : Type u} [Group I] {M : Type v} [AddCommGroup M]
    (ρ : Representation ℤ I M) (A : CommRingCat.{v}),
    let j := restrictMap A (Coinvariants.mk ρ).toAddMonoidHom
    IsClosedImmersion j.hom.hom.left ∧
    (∀ (U : Over (Spec A)) (x : U ⟶ (groupScheme A M).X),
      (∀ σ : I, x ≫ (restrictMap A (ρ σ).toAddMonoidHom).hom.hom = x) ↔
        ∃! y : U ⟶ (groupScheme A (Coinvariants ρ)).X, y ≫ j.hom.hom = x) ∧
    (∀ {N : Type v} [AddCommGroup N] (τ : Representation ℤ I N) (f : ρ.IntertwiningMap τ),
      restrictMap A (Coinvariants.map ρ τ f).toAddMonoidHom ≫ j =
        restrictMap A (Coinvariants.mk τ).toAddMonoidHom ≫ restrictMap A f.toLinearMap.toAddMonoidHom) ∧
    (∀ (S : Subgroup I) [S.Normal] (g : I),
      let i := restrictMap A (Coinvariants.mk (ρ.comp S.subtype)).toAddMonoidHom
      restrictMap A (toCoinvariants ρ S g).toAddMonoidHom ≫ i =
        i ≫ restrictMap A (ρ g).toAddMonoidHom)

end Langlands.Ngo.Local
