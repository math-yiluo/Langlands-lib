import Langlands.Stabilization.Ordinary.Local.TorusSplitCoordinates
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.MultiplicativePointTopology

/-! # Algebraic characters on coefficient points of a torus -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

/-- The integral form on the cocharacter lattice given by an algebraic
character, with the lifted scalars of the tensor model. -/
def latticeForm {E : Type u} [Field E] (S : CommGroupScheme (Spec (CommRingCat.of E)))
    (χ : characterLattice S) : cocharacterLattice S →ₗ[ULift.{u} ℤ] ULift.{u} ℤ :=
  (AddEquiv.ulift.symm.toAddMonoidHom.comp
    (latticePairing S χ).toAddMonoidHom).toIntLinearMap.restrictScalars (ULift.{u} ℤ)

/-- Extend the torus to the splitting field, then evaluate a character on
its points over a further extension. -/
def splitCharacter (F E L : Type u) [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (χ : characterLattice (baseChanged F E T)) :
    affinePoints T.toGrp (CommAlgCat.of F L) →* Lˣ :=
  (Gm.affineUnitsEquiv (CommRingCat.of E) (CommAlgCat.of E L)).toMonoidHom.comp
    ((affinePointsTarget (baseChanged F E T).toGrp (CommGroupScheme.groupHom χ)
      (CommAlgCat.of E L)).comp (affinePointsBaseChangeMulEquiv F E L T.toGrp).toMonoidHom)

end TorusNorm

open TorusNorm

/-- All integral forms come from algebraic characters. Their evaluations
induce the affine point topology and pair with cocharacters by powers. -/
def TorusPointCharactersStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    Function.Bijective (latticeForm (baseChanged F E T)) ∧
    ∀ (L : Type u) [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
      [TopologicalSpace L] [IsTopologicalRing L],
      letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F L)
      Topology.IsInducing (fun y => fun χ => splitCharacter F E L T χ y) ∧
      ∀ (χ : characterLattice (baseChanged F E T)) (x : Lˣ)
        (ν : cocharacterLattice (baseChanged F E T)),
        splitCharacter F E L T χ (towerEvaluation F E L T
          (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] ν)).toMul = x ^ latticePairing (baseChanged F E T) χ ν

end Langlands.Stabilization.Ordinary.Local
