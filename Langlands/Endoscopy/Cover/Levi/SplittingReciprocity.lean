import Langlands.Endoscopy.Cover.Levi.SplittingCoordinates
import Langlands.Endoscopy.Cover.Levi.OrbitEvaluation
import Langlands.Endoscopy.Cover.Levi.StabilizerRelations

/-! # Finite stabilizers and the normalization on Weil restrictions -/

namespace Langlands.Endoscopy.Cover

open TorusLLC SplittingCorrespondence

/-- Identify the finite stabilizer map with the absolute reciprocity of the
embedded field, for every intermediate field in the finite extension. -/
def IsEmbeddedReciprocity {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] [Algebra K (AlgebraicClosure F)]
    [IsScalarTower F K (AlgebraicClosure F)] {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) (r : Reciprocity ρ) : Prop :=
  ∀ E : IntermediateField F K,
    let j := (IsScalarTower.toAlgHom F K (AlgebraicClosure F)).comp E.val
    let A := E.fixingSubgroup.comap (projection K ρ).toMonoidHom
    A = weilSubgroup ρ j.fieldRange ∧ ∀ v : weilSubgroup ρ j.fieldRange,
      artin K ρ r A v = Units.map E.val.toMonoidHom (extensionReciprocity j r v)

/-- Transport the abelianization and induced-torus normalizations to every
intermediate field in a finite Galois extension. -/
def SplittingReciprocityStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [LocallyCompactSpace F] [CharZero F]
    (K : Type) [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) {r : Reciprocity ρ} (A : NormalizedFamily ρ r),
    DenseRange ρ →
    let q := projection K ρ
    let art := artin K ρ r
    Function.Surjective q ∧ IsEmbeddedReciprocity K ρ r ∧
    IsStabilizerAbelianization q art ∧ IsSplittingInduced q art (ofAbsolute K ρ A.correspondence)

end Langlands.Endoscopy.Cover
