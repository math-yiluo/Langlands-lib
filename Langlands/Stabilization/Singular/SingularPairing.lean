import Langlands.Endoscopy.LocalDuality.TorusRestrictionTheorem
import Langlands.Endoscopy.LocalDuality.EllipticProjection
import Langlands.Endoscopy.Weighted.DescendedTorusPairing

/-! # Computing the local weight through an elliptic maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality Endoscopy.Weighted
set_option autoImplicit false
universe u

/-- Evaluation of a fixed dual centre representative on the invariant of a
local class. The definition uses the natural injection for inner forms. -/
def singularPairing (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I)
    (κ : fixedDual (fundamentalGroupGalois F I K hI)) (x : SchemeH1 F K I) : ℂˣ :=
  torsionRestriction (fundamentalGroupGalois F I K hI) κ
    (((reductiveInvariant_holds F K).1 I hI).1 x).exists.choose

/-- Torus restriction of the local weight, surjectivity on classes from
an elliptic maximal torus, and determination of the weight by that torus. -/
def SingularPairingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I),
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
      (i : T.toGrp ⟶ I) (κ : fixedDual (fundamentalGroupGalois F I K hI)) (x : TorusH1 F K T),
      singularPairing F K I hI κ (schemeH1Map F K i x) =
        descendedTate F K T hT (fixedCentreRestriction F K T hT I hI i κ) x) ∧
    ∀ a : Choice F I, IsEllipticChoice F K a →
      Finite (SchemeH1 F K I) ∧ Function.Surjective (schemeH1Map F K a.inclusion) ∧
      ∀ (κ : fixedDual (fundamentalGroupGalois F I K hI)) (w : SchemeH1 F K I → ℂˣ),
        w = singularPairing F K I hI κ ↔ ∀ x : TorusH1 F K a.torus,
          w (schemeH1Map F K a.inclusion x) = descendedTate F K a.torus a.isMaximal.1
            (fixedCentreRestriction F K a.torus a.isMaximal.1 I hI a.inclusion κ) x

end Langlands.Stabilization.Singular
