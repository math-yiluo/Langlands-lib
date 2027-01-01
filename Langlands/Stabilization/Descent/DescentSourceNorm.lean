import Langlands.Stabilization.Descent.ParameterCoordinates

/-! # Source orbit norms and the adjoint torus in MW III.6.2 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open TwistedElliptic PrenormParameters

/-- On the geometric source torus the norm uses one period of the absolute
root. Its simultaneous kernel over all roots is the product of the centre
and the image of `1 - θ`. -/
def DescentSourceNormStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : MW.Frame L)
    (t : A.T.Points),
    (∀ a : A.T.OrbitRoot, GeometricRoot.value a.normRoot (A.T.conorm t) =
      ∏ j ∈ Finset.range a.toRoot.period,
        GeometricRoot.value a.α ((⇑A.T.twist.symm)^[j] t)) ∧
    ((∀ a : A.T.OrbitRoot, GeometricRoot.value a.normRoot (A.T.conorm t) = 1) ↔
      ∃ (z : centre A) (y : A.T.Points), t = z.val * (y / A.T.twist y))

end Langlands.Stabilization.Descent
