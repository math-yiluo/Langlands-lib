import Langlands.Endoscopy.LocalDuality.EllipticTorus

/-! # Elliptic maximal tori of arbitrary connected reductive local groups -/

open AlgebraicGeometry
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
set_option autoImplicit false
universe u

/-- Existence in every connected reductive group, in particular the
connected reductive full centralizer of a singular element. -/
def EllipticChoiceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive I →
    ∃ a : Choice F I, IsEllipticChoice F K a

end Langlands.Stabilization.Singular
