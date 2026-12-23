import Langlands.Endoscopy.Weighted.RaoRadical
import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.Endoscopy.Weighted.WallPolynomial

/-! # Inverting the radical substitution in the orbit chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm TorusCancellation

universe t

attribute [local instance] radicalTop

/-- A vector obtained by applying an algebraic representation to a fixed
vector and taking fixed linear combinations of the entries. -/
def RadicalOrbit.AlgebraicVector {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    (R : RadicalOrbit F S) {κ : Type} (r : rationalPoints R.G → κ → F) : Prop :=
  ∃ (m : ℕ) (ρ : MatrixRepresentation R.G (Fin m)) (v : Fin m → F)
    (f : (Fin m → F) →ₗ[F] (κ → F)), ∀ g,
      r g = f ((ρ.rationalMatrix g : Matrix (Fin m) (Fin m) F).mulVec v)

/-- Recover the original radical on the generic set. The inverted coordinates
use only the product of the root walls as denominator. Finite lists of
algebraic vectors evaluated at the inverse radical give triangular outputs. -/
def RaoInverseStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {R : RadicalOrbit F S} [IsTopologicalGroup (rationalPoints R.G)], Dense (positions F S) →
    ∀ (E : (Fin R.n → F) ≃ₜ RationalPoint.unipotent R.χ), R.FilteredExp E →
    ∀ {G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G₀.X.left]
      [IsAffineHom G₀.X.hom] [Smooth G₀.X.hom]
      (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G₀)
      {α : Type} [Fintype α] (i : (α → F) →ₗ[F] RationalLie.Space G₀),
    Function.Injective i → LinearMap.range i ≤ RationalLie.weightsFrom χ 1 →
    ∀ (k : G₀ ⟶ R.G) (E₀ : (α → F) → rationalPoints G₀)
      (ζ : (α → F) → RationalPoint.levi R.χ),
    (∀ x, IsLieExponential G₀ (i x) (E₀ x)) →
    (∀ x, (ζ x).val = rationalPoints.map k (E₀ x)) → (∀ x, R.Compatible (ζ x)) →
    ∀ (β : Type) [Fintype β],
    ∃ y : Torus F I → ((α ⊕ β) ⊕ Fin R.n → F) → Fin R.n → F,
      (∀ j, (fun b z => y b z j) ∈ wallAlgebra F _ R.root) ∧
      (∀ b ∈ positions F S, ∀ x u n,
        E (y b (Sum.elim (Sum.elim x u) (E.symm (radicalChange R.χ (R.a b * ζ x) n)))) = n) ∧
      ∀ (Λ κ : Type) [Fintype Λ] [Fintype κ] (r : Λ → rationalPoints R.G → κ → F),
        (∀ ω, R.AlgebraicVector (r ω)) → ∃ D : ℕ, ∀ ω,
          TriangularOutput (positions F S) D (fun j b z => r ω (E (y b z)).val⁻¹ j) ∧
          ∀ b, Continuous (fun z => r ω (E (y b z)).val⁻¹)

end Langlands.Endoscopy.Weighted.Unramified
