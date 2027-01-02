import Langlands.Stabilization.Descent.DescentGeometry

/-! # The signed multipliers for a quasi-split inner host -/

set_option autoImplicit false
open CategoryTheory
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentGeometry Nonstandard Endoscopy.Nonstandard

/-- In an inner row, the pinned twist is trivial and the two lifts of
any signed index agree. Every coroot multiplier is one. -/
def DescentInnerFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (P : A.Parameters) (p : Pair P.source) {G B : Pinned F} (T : Triple G B)
    (R : Row P p T), A.X.QuasiSplitInner → R.Realized →
    R.chart.twist = Iso.refl _ ∧
    (∀ a : R.frame.T.OrbitRoot, a.toRoot.period = 1 ∧ ¬ a.toRoot.Short) ∧
    ∀ i, R.ambient i = R.partner i ∧ T.b i = 1

end Langlands.Stabilization.Descent
