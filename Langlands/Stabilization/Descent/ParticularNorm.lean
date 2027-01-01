import Langlands.Stabilization.Descent.ParticularLiftComparison
import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceSteps

/-! # The change on parameters for the pinned maximal element -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory Field
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot GeometricCoefficients StableParameters
open ParticularLift

namespace ParticularNorm

variable {F : Type} [Field F] [NumberField F] {X Y : Triplet F} {C B : Coordinates F}
    (A : Framed X C) (D : Framed Y B) (c : ConormChart A.frame.T D.frame.T.R.T)

/-- Action of a Weyl element in the chosen parent model. -/
def act (v : C.W) : MulAut A.frame.T.Target :=
  (show A.frame.T.weyl from cast (congrArg Coordinates.W A.source) v).val

/-- Compatibility of the chart origins with descent, tested at the identity. -/
def Origin (z : PrenormParameters.centre D.frame) : Prop :=
  ∀ σ : absoluteGaloisGroup F, D.model.base σ (D.frame.T.conorm z.val) =
    D.frame.T.conorm (c.w (A.model.base σ 1) * z.val)

/-- Conditions on the geometric torus identification, independent of a
change of parameters. -/
structure Geometric : Prop where
  ordinary : D.chart.twist = Iso.refl _
  roots : c.Realizes D.chart.quasiSplit.isConnectedReductive D.frame.T.R.t
    (A.frame.T.endoPairs 1)
  galois : ∀ σ : absoluteGaloisGroup F, discrepancy c.w.symm σ ∈ A.frame.T.weyl

end ParticularNorm

/-- Construct the VII.1.7 map before choosing the global norm entry in
`System.Parameters`. Its shift is the discrepancy on the parent torus. -/
def ParticularNormStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X Y : Triplet F} {C B : Coordinates F}
    (A : Framed X C) (D : Framed Y B) (c : ConormChart A.frame.T D.frame.T.R.T),
    ParticularNorm.Geometric A D c →
    ((∀ σ, A.inner.z σ = 1) → (∀ σ, D.inner.z σ = 1) → ParticularNorm.Origin A D c 1) ∧
    ∀ z : PrenormParameters.centre D.frame, ParticularNorm.Origin A D c z →
      ∃ f : Change B C, f.IsEndoscopic ∧
        (∀ σ, ParticularNorm.act A (f.shift σ) = discrepancy c.w.symm σ) ∧
        ∃ h : Aligned A D f, h.c = c ∧ h.z = z

end Langlands.Stabilization.Descent
