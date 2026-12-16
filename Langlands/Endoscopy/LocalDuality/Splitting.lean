import Langlands.Endoscopy.LocalDuality.AbelianH1
import Langlands.GroupScheme.GaloisPointTower
import Langlands.GroupScheme.Torus.PointsTensorGalois

/-! # First cohomology of a torus over a finite splitting field -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open CategoryTheory _root_.AlgebraicGeometry TwistedConjugacy StableOrbit
open GroupScheme GroupScheme.TorusPointsTensorGalois ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

/-- Locally constant classes on geometric points of the commutative group scheme. -/
abbrev TorusH1 (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K))

/-- Finite cohomology in the tensor model, with multiplicative group law. -/
abbrev TensorH1 (F E : Type u) [Field F] [Field E] [Algebra F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Multiplicative (groupCohomology.H1 (unitsRepresentation F E ⊗ latticeRepresentation F E T))

/-- The comparison on a cocycle is tensor evaluation followed by inflation. -/
def IsSplittingMap (F E K : Type u) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (e : TensorH1 F E T ≃* TorusH1 F K T) : Prop :=
  ∀ z : groupCohomology.cocycles₁ (unitsRepresentation F E ⊗ latticeRepresentation F E T),
    ∃ (c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (hc : IsLocallyConstant c.val),
      (∀ σ : K ≃ₐ[F] K, c.val σ = GaloisPoint.relativeExtend F E K T.toGrp
        (coefficientEvaluation F E T (z (σ.restrictNormal E))).toMul) ∧
      e (Multiplicative.ofAdd (groupCohomology.H1π _ z)) = lcClass c hc

/-- Tensor evaluation over any finite Galois splitting field identifies first
cohomology with locally constant classes over the separable closure. -/
def TorusSplittingStatement : Prop :=
  ∀ (F E K : Type u) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    [FiniteDimensional F E] [IsGalois F E] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    IsSplitTorus (baseChanged F E T).toGrp →
      ∃! e : TensorH1 F E T ≃* TorusH1 F K T, IsSplittingMap F E K T e

end Langlands.Endoscopy.LocalDuality
