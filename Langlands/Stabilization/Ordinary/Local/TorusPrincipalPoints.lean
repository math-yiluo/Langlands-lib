import Langlands.Stabilization.Ordinary.Local.TorusPointDescent
import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishing

/-! # Rational torus points and the local coordinates of principal idèles -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Tate
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct NumberField
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u

/-- The rational and local point equivalences commute with the diagonal
embedding at every place with full decomposition group. -/
def TorusPrincipalPointsStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left], IsSplitTorus (baseChanged F E T).toGrp →
    ∃ r : (unitsRepresentation F E ⊗ latticeRepresentation F E T).ρ.invariants ≃+
        Additive (affinePoints T.toGrp (CommAlgCat.of F F)),
      (∀ a, (GaloisPoint.extend F E T.toGrp).toAdditive (r a) =
        coefficientEvaluation F E T a.val) ∧
      ∀ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M),
        letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
        ∃ e : (M ⊗ latticeRepresentation F E T).ρ.invariants ≃+
            Additive (affinePoints T.toGrp (CommAlgCat.of F (P.v.adicCompletion F))),
          (∀ b, (GaloisPoint.relativeExtend F (P.v.adicCompletion F) (P.w.1.adicCompletion E)
            T.toGrp).toAdditive (e b) = localEvaluation F E (P.v.adicCompletion F)
              (P.w.1.adicCompletion E) T P.dec M P.q b.val) ∧
          ∀ a, P.readAt e (principal (latticeRepresentation F E T) a) =
            (GaloisPoint.extend F (P.v.adicCompletion F) T.toGrp).toAdditive (r a)

end Langlands.Stabilization.Ordinary.Local
