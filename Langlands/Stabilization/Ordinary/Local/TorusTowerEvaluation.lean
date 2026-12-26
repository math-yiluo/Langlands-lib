import Langlands.GroupScheme.Torus.PointsTensorGalois
import Langlands.GroupScheme.Torus.CocharacterFieldValue

/-! # Evaluating torus points over extensions of the splitting field -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

/-- Use the cocharacters over the splitting field even when evaluating
units over a larger field. -/
def towerEvaluation (F E L : Type u) [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    Additive Lˣ ⊗[ULift.{u} ℤ] cocharacterLattice (baseChanged F E T) →ₗ[ULift.{u} ℤ]
      Additive (affinePoints T.toGrp (CommAlgCat.of F L)) :=
  (coefficientEvaluation F L T).comp (TensorProduct.map LinearMap.id
    ((cocharacterLattice.towerExtension F E L T).toIntLinearMap.restrictScalars (ULift.{u} ℤ)))

end TorusNorm

open TorusNorm

/-- Evaluation using the original cocharacters is bijective, gives the
expected values on pure tensors and respects compatible automorphisms. -/
def TorusTowerEvaluationStatement : Prop :=
  ∀ (F E L : Type u) [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsSplitTorus (baseChanged F E T).toGrp →
    Function.Bijective (towerEvaluation F E L T) ∧
    (∀ (x : Lˣ) (ν : cocharacterLattice (baseChanged F E T)),
      towerEvaluation F E L T (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] ν) =
        Additive.ofMul (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) L x)) ∧
    (∀ (x : Eˣ) (ν : cocharacterLattice (baseChanged F E T)),
      towerEvaluation F E L T (Additive.ofMul (Units.map (algebraMap E L).toMonoidHom x)
          ⊗ₜ[ULift.{u} ℤ] ν) = Additive.ofMul (Lie.affineMap T.toGrp (IsScalarTower.toAlgHom F E L)
            (coefficientEvaluation F E T (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] ν)).toMul)) ∧
    ∀ (σ : E ≃ₐ[F] E) (τ : L ≃ₐ[F] L), (∀ x, τ (algebraMap E L x) = algebraMap E L (σ x)) →
      ∀ (x : Lˣ) (ν : cocharacterLattice (baseChanged F E T)),
        towerEvaluation F E L T (Additive.ofMul (Units.map τ.toMonoidHom x) ⊗ₜ[ULift.{u} ℤ]
          cocharacterLattice.galoisRepresentation F E T σ ν) =
        Additive.ofMul (GaloisPoint.conjugate F L T.toGrp τ
          (towerEvaluation F E L T (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] ν)).toMul)

end Langlands.Stabilization.Ordinary.Local
