import Langlands.Endoscopy.Transfer.SemisimpleDescent

/-! # Centralizers and component indices in a semisimple slice -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Inclusion of the group parametrizing the slice, before translation. -/
noncomputable abbrev Slice.inclusion {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (s : Slice θ M) : M ⟶ G :=
  s.iso.hom ≫ identityComponentι s.model.Z ≫ s.model.i

/-- On an invariant neighborhood the geometric and rational transporters
belong to the full centralizer of the base point. The lower group recovers
the neutral stabilizer. The index counts also the components meeting
the stabilizer of the perturbation. -/
def SliceCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} (s : Slice θ M), IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    let j := rationalPoints.map s.inclusion
    let A := rationalTwist θ
    let e := baseChangeBasePoint (toAlgebraicClosure F) G
    let B := rationalTwist ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)
    ∃ U : Set (rationalPoints M), IsOpen U ∧ 1 ∈ U ∧
      (∀ m, ∀ z ∈ U, m⁻¹ * z * m ∈ U) ∧
      ∀ z ∈ U,
        (∀ w ∈ U,
          (∀ g, B.conj g (e (s.embed z)) = e (s.embed w) ↔
            g ∈ B.centralizer (e s.point) ∧ g⁻¹ * e (j z) * g = e (j w)) ∧
          (∀ g, A.conj g (s.embed z) = s.embed w ↔
            g ∈ A.centralizer s.point ∧ g⁻¹ * j z * g = j w)) ∧
        let Z := A.centralizer (s.embed z)
        let C := (rationalTwist (Iso.refl M)).centralizer z
        C.map j = j.range ⊓ Z ∧
        ∀ (P : SemisimpleModel θ (s.embed z)) (Q : SemisimpleModel (Iso.refl M) z),
          SubgroupFunctor.range (identityComponentι P.Z ≫ P.i) =
            SubgroupFunctor.range (identityComponentι Q.Z ≫ Q.i ≫ s.inclusion) ∧
          neutralPoints P.i = (neutralPoints Q.i).map j ∧
          componentIndex (neutralPoints P.i) Z =
            componentIndex (j.range ⊓ Z) Z * componentIndex (neutralPoints Q.i) C

end Langlands.Endoscopy.Transfer.Descent
