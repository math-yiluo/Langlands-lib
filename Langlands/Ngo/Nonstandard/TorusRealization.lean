import Langlands.Ngo.Nonstandard.CharacterNaturality
import Langlands.GroupScheme.Torus.AbsoluteCharacterEquivalenceStatement

/-! # Realizing a paired rational character map on field tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open scoped TensorProduct

namespace Langlands.Ngo.Nonstandard

universe u

/-- The actual integral character lattice over the separable closure of the ground field. -/
abbrev geometricCharacters {F : Type u} [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T)

/-- Galois action written in the given integral coordinates. -/
def latticeAction {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) : X →ₗ[ℤ] X :=
  e.symm.toLinearMap.comp ((characterLattice.galoisRepresentation F (SeparableClosure F) T σ).comp
    e.toLinearMap)

/-- The rational comparison intertwines the actual Galois actions of the two tori. -/
def CompatibleTori {A B : BasedDatum} (ψ : Isogeny A B) {F : Type u} [Field F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  ∀ σ, CompatibleSquare ψ ψ (latticeAction e σ) (latticeAction d σ)

/-- The geometric pullback of a field morphism represents a specified integral multiple
of the rational comparison in the given coordinates. -/
def RepresentsMultiple {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃ₗ[ℤ] geometricCharacters T) (d : Y ≃ₗ[ℤ] geometricCharacters U)
    (φ : (ℚ ⊗[ℤ] Y) ≃ₗ[ℚ] (ℚ ⊗[ℤ] X)) (n : ℕ) (f : T ⟶ U) : Prop :=
  ∀ y, ratMap X (e.symm (characterLattice.pullback
    ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map f) (d y))) =
      n • φ (ratMap Y y)

/-- Clearing denominators in both directions and descending to the field gives two
morphisms whose composites are power maps. -/
def TorusRealizationStatement {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  IsTorus T.toGrp → IsTorus U.toGrp → GoodPrime ψ p → CompatibleTori ψ e d →
  ∃ (n : ℕ) (f : T ⟶ U) (g : U ⟶ T), p.Coprime n ∧
    RepresentsMultiple e d ψ.pull n f ∧ RepresentsMultiple d e ψ.pull.symm n g ∧
    f ≫ g = (n ^ 2 : ℕ) • 𝟙 T ∧ g ≫ f = (n ^ 2 : ℕ) • 𝟙 U

/-- Any two representatives of the same rational map agree after cross multiplication. -/
def TorusMultipleStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  IsTorus T.toGrp → IsTorus U.toGrp →
  ∀ (m n : ℕ) (f g : T ⟶ U), RepresentsMultiple e d ψ.pull m f →
    RepresentsMultiple e d ψ.pull n g → n • f = m • g

end Langlands.Ngo.Nonstandard
