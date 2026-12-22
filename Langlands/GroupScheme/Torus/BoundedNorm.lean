import Langlands.GroupScheme.Torus.AffineValues
import Langlands.GroupScheme.Torus.BoundedSequences
import Langlands.GroupScheme.Torus.AffineDiagonalizableGraph
import Mathlib.FieldTheory.Galois.Basic

/-! # Galois descent of a bounded translate -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.CommutativeAlgebra.StronglyGraded

namespace Langlands.GroupScheme.CharacterAction

/-- A sequence whose invariant functions are bounded over a finite Galois
splitting field admits a bounded translate over the original valued field.
The translating group is required to be a closed diagonalizable subgroup with
free character group only after extension to the splitting field. -/
def BoundedNormStatement : Prop :=
  ∀ (R F L : Type u) [CommRing R] [Field F] [Field L] [Algebra R F]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    (P : ValuationSubring F) (O : ValuationSubring L) [IsDiscreteValuationRing O],
    (∀ (σ : L ≃ₐ[F] L) (x : ℕ → L), x ∈ boundedSequences O →
      (fun n => σ (x n)) ∈ boundedSequences O) →
    (∀ x : ℕ → F, (fun n => algebraMap F L (x n)) ∈ boundedSequences O →
      x ∈ boundedSequences P) →
    ∀ (G J : GroupScheme (Spec (CommRingCat.of R))) [IsAffine G.X.left] [IsAffine J.X.left]
      [IsAffine ((GroupScheme.baseChange (algebraBaseMap R L)).obj G).X.left]
      (i : J ⟶ G) (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
      (e : (Diagonalizable.groupScheme (CommRingCat.of L) M).toGrp ≅
        (GroupScheme.baseChange (algebraBaseMap R L)).obj J)
      (g : Lie.AffinePoints G (ℕ → F)),
      let H := (GroupScheme.baseChange (algebraBaseMap R L)).obj G
      let j := e.hom ≫ (GroupScheme.baseChange (algebraBaseMap R L)).map i
      let x := Lie.affineMap G ((IsScalarTower.toAlgHom R F L).compLeft ℕ) g
      let y := (AffineCoordinates.pointEquiv H (CommAlgCat.of L (ℕ → L))).symm
        ((Lie.affineBaseChangeEquiv R L G (ℕ → L)).symm x)
      IsClosedSubgroup j →
      (∀ z ∈ degreeZero (c := (coaction (ofTranslation j)).hom.toRingHom),
        y.hom z ∈ boundedSequences O) →
      ∃ t : Lie.AffinePoints J (ℕ → F),
        AffineCoordinates.values G ((t ≫ i.hom.hom) * g) ⊆ (boundedSequences P : Set (ℕ → F))

end Langlands.GroupScheme.CharacterAction
