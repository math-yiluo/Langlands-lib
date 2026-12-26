import Langlands.Stabilization.Ordinary.Local.TorusTowerEvaluation
import Langlands.GroupScheme.GaloisPointTower
import Mathlib.RepresentationTheory.Invariants

/-! # Invariant tensors as points over the ground field of a local extension -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

/-- Change the units in a local tensor using the chosen representation
isomorphism and evaluate the cocharacters over the larger field. -/
def localEvaluation (F E K L : Type u) [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Algebra K L]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (m : (L ≃ₐ[K] L) →* (E ≃ₐ[F] E)) (M : Rep.{u} (ULift.{u} ℤ) (E ≃ₐ[F] E))
    (q : Rep.res m M ≅ unitsRepresentation K L) :
    (M ⊗ latticeRepresentation F E T).V →ₗ[ULift.{u} ℤ]
      Additive (affinePoints T.toGrp (CommAlgCat.of F L)) :=
  (towerEvaluation F E L T).comp (TensorProduct.map q.hom.hom.toLinearMap LinearMap.id)

end TorusNorm

open TorusNorm

/-- The descent isomorphism is specified by the values of the extended points. -/
def TorusPointDescentStatement : Prop :=
  ∀ (F E K L : Type u) [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [Algebra F K] [Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L] [IsGalois K L]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (m : (L ≃ₐ[K] L) →* (E ≃ₐ[F] E)), Function.Surjective m →
    (∀ (τ : L ≃ₐ[K] L) (x : E), τ (algebraMap E L x) = algebraMap E L (m τ x)) →
    ∀ (M : Rep.{u} (ULift.{u} ℤ) (E ≃ₐ[F] E)) (q : Rep.res m M ≅ unitsRepresentation K L),
    ∃ e : (M ⊗ latticeRepresentation F E T).ρ.invariants ≃+
        Additive (affinePoints T.toGrp (CommAlgCat.of F K)),
      ∀ a, (GaloisPoint.relativeExtend F K L T.toGrp).toAdditive (e a) =
        localEvaluation F E K L T m M q a.val

end Langlands.Stabilization.Ordinary.Local
