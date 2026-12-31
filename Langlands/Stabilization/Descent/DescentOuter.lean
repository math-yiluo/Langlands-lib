import Langlands.Stabilization.Descent.ParameterDescent

/-! # Excluding the particular twists in the inner case of MW VII.3.4 -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients Endoscopy.SimultaneousTransfer

universe u

/-- Geometric innerness of a restricted pinned automorphism forces trivial
action on the roots. In particular the four particular foldings do not
occur in the inner part of a system. -/
def DescentOuterStatement : Prop :=
  (∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (H : GroupScheme (Spec (CommRingCat.of E)))
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (p : SplitPinning H) (θ : p.Iso p),
    GeometricallyInner (AffineWeil.mapIso F E θ.groupIso) → θ.indexEquiv = 1) ∧
  (∀ {F : Type} [Field F] [NumberField F] (X : Triplet F),
    GeometricallyInner X.twist → ¬ X.Particular) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (S : System.{u} F V),
    System.Parameters.InnerExclusion (S := S) ∧
    ∀ (P : S.Parameters) (i : S.Inner), (P.data i.val).exceptional = ∅

end Langlands.Stabilization.Descent
