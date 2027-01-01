import Langlands.Stabilization.Descent.DescentChild
import Langlands.Stabilization.Descent.ParameterPairs

/-! # Reading the child on the ordinary pinned model -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentChild

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic
open PrenormParameters

/-- The stable class injection obtained by ordinary prenorms in an untwisted
frame exists. At any occurrence using that parametrization, read the actual
stable classes in the rational chart of the given inner form. -/
def FrameStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (A : Input F V)
    {L : QuasiSplitChart F} (H : MW.Frame L) (D : TwistedInnerForm A.X.twist L)
    (M : Model H D) (C : Comparison M), L.twist = Iso.refl L.group →
    ∃ χ : ↥A.X.space.Class ↪ Stab M.coords,
      (∀ (a : A.Point) (ha : IsQuasiSemisimple A.X.twist a.val),
        χ ⟨_, Set.mem_range_self a⟩ = C.phi (chiOrd A.X.group.reductive H D
          (MW.cls A.X.group.reductive ⟨a.val, ha⟩))) ∧
      ∀ (P : A.Parameters) (hs : P.source = M.coords),
        (∀ O, cast (congrArg Stab hs) (P.chi O) = χ O) → Nonempty (Readout P)

end Langlands.Stabilization.Descent.DescentChild
