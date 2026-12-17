import Langlands.GroupScheme.FixedWeil.CoverMap
import Langlands.CommutativeAlgebra.NormalizedCover
import Mathlib.FieldTheory.Galois.Basic

/-! # Generic and normalized branch evaluation on the fixed Weil restriction -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open GroupScheme CommutativeAlgebra.NormalizedCover Multiplicative

universe u v w t

variable {R F C X : Type u} [CommRing R] [Field F] [Algebra R F] [CommRing C]
    [Algebra R C] [AddCommGroup X] {L : Type v} [Field L] [Algebra F L]
    {W : Type w} [Group W] (ρ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (x : F ⊗[R] C →ₐ[F] L)

/-- Evaluate generic points of the fixed Weil group on a branch of the cover. -/
def weilGenericEval : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) F) →*
    (Multiplicative X →* Lˣ) :=
  (MonoidHom.compHom (Units.map (x.toMonoidHom.comp
    (Algebra.TensorProduct.comm R C F).toMonoidHom))).comp
    (FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) F)).subtype

/-- Evaluate sections of the normalized fixed Weil group on the same branch. -/
def weilNormalizedEval :
    FixedWeil.points (action F ρ) τ (CommAlgCat.of (CommRingCat.of R) R) →*
      (Multiplicative X →* Lˣ) :=
  (MonoidHom.compHom (Units.map (x.toMonoidHom.comp
    ((integralClosure R (F ⊗[R] C)).val.toMonoidHom.comp
      (Algebra.TensorProduct.rid R R (algebra R F C)).toMonoidHom)))).comp
    (FixedWeil.points (action F ρ) τ (CommAlgCat.of (CommRingCat.of R) R)).subtype

/-- Evaluation identifies the generic and normalized groups on points. It respects the
pullback along normalization and restriction of sections to the generic point. -/
def FixedWeilDescentStatement : Prop :=
  ∀ {R F C X : Type u} [CommRing R] [Field F] [Algebra R F] [CommRing C] [Algebra R C]
    [Module.Finite R C] [AddCommGroup X] {L : Type v} [Field L] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    {W : Type w} [Group W] [Finite W] {I : Type t} [Group I]
    (ρ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (x : F ⊗[R] C →ₐ[F] L) (θ : I →* (L ≃ₐ[F] L)) (π : I →* W),
    Module.finrank F (F ⊗[R] C) = Nat.card W →
    Function.Injective (fun w => x.comp (genericAction F ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (x a) = x (genericAction F ρ (π i) a)) →
    let descends := fun p : Multiplicative X →* Lˣ =>
      ∀ i m, p (ofAdd (τ (π i) m)) = Units.map (θ i).toMonoidHom (p (ofAdd m))
    let y := x.comp (generic R F C)
    let pull := FixedWeil.coverMapHom ρ (action F ρ) τ (pullback R F C) (action_pullback F ρ)
      (CommAlgCat.of (CommRingCat.of R) F)
    let res := FixedWeil.map (action F ρ) τ
      (CommAlgCat.ofHom (R := CommRingCat.of R) (Algebra.ofId R F))
    Function.Injective (weilGenericEval ρ τ x) ∧
    (∀ p, p ∈ (weilGenericEval ρ τ x).range ↔ descends p) ∧
    Function.Injective (weilNormalizedEval ρ τ x) ∧
    (∀ p, p ∈ (weilNormalizedEval ρ τ x).range ↔ descends p ∧ ∀ m, IsIntegral R (p m : L)) ∧
    (∀ q, weilGenericEval (action F ρ) τ y (pull q) = weilGenericEval ρ τ x q) ∧
    (∀ q, weilGenericEval (action F ρ) τ y (res q) = weilNormalizedEval ρ τ x q)

end Langlands.Ngo.Local
