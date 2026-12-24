import Langlands.Stabilization.Ordinary.Local.TorusTruncation

/-! # Character coordinates of idèle tensors at the remaining places -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Global Langlands.Global.AdelicFunctoriality
open scoped MonoidalCategory NumberField

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

/-- Evaluate the second tensor factor by a character of the lattice. -/
def contract {R : Type u} [CommRing R] {G : Type u} [Group G] {D : Rep.{u} R G}
    (M : Rep.{u} R G) (φ : D.V →ₗ[R] R) : (M ⊗ D).V →ₗ[R] M.V :=
  (TensorProduct.rid R M.V).toLinearMap.comp
    (TensorProduct.map (LinearMap.id (R := R) (M := M.V)) φ)

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]

/-- Restriction to the archimedean places and the selected finite places. -/
def components (W : Finset (FinitePlace E)) : Additive (Ideles E) →+ Additive (LocalUnits W) where
  toFun x := Additive.ofMul (localComponents W x.toMul)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- All integral character coordinates of the selected components. -/
abbrev CharacterValues (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (W : Finset (FinitePlace E)) :=
  (D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) → Additive (LocalUnits W)

/-- Contract and project an idèle tensor at every character. -/
def coordinates (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (W : Finset (FinitePlace E)) :
    (adelic D).ρ.invariants →+ CharacterValues D W :=
  AddMonoidHom.pi fun φ => (components W).comp
    ((contract (relativeIdeleRepresentation F E) (D := D) φ).toAddMonoidHom.comp
      (adelic D).ρ.invariants.subtype.toAddMonoidHom)

end TorusNorm

open TorusNorm

/-- These coordinates are continuous on pure tensor norms, are supported at
infinity and the conjugates of the selected places, and kill insertions at
other finite places with full decomposition group. -/
def TorusCoordinatesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (W : Finset (FinitePlace E)),
    (∀ d : D, Continuous (fun x : Ideles E =>
      coordinates D W (normToInvariants (adelic D) (TorusNorm.pure D x d)))) ∧
    (∀ S : Finset (FinitePlace E),
      (∀ w ∈ W, ∀ σ : E ≃ₐ[F] E, finitePlaceEquiv σ.toRingEquiv w ∈ S) →
      Supported S (coordinates D W)) ∧
    (∀ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M), P.w.1 ∉ W →
      ∀ a : (M ⊗ D).ρ.invariants, coordinates D W (insertTensor D P.inclusion a) = 0)

end Langlands.Stabilization.Ordinary.Local
