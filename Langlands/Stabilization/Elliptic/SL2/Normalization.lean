import Langlands.Stabilization.Elliptic.RegularOrbitalData
import Langlands.Stabilization.Elliptic.SL2.Measures
import Langlands.Stabilization.Elliptic.SL2.StrongIndex
import Langlands.Stabilization.Elliptic.SL2.Obstruction

/-! # Comparison of orbital normalizations for SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The general regular elliptic term and its normalized orbital integrals in
trace coordinates, with independent choices of centralizer measures. -/
def NormalizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F)),
    (∀ t, (e t).geometric = I.cl t) →
    let j := InnerIdentification.refl (group F)
    (∀ t, j.image (e t) = I.cl t ∧
      Coefficient.tauOne (torusAction (e t).rep.a) (torusAction_open (e t).rep.a) = 2) ∧
    ∀ (m : RegularOrbitalData j) (V : TorusVolumes p) (M : OrbitalData I m.dg),
      M.Transported V →
      ∀ (f : AdelicGroupPoints F (group F) → ℂ), Continuous f → HasCompactSupport f →
        m.regularTerm f = M.elliptic f V ∧
        ∀ t, m.stableOrbital f (e t) = traceVolume I V t * M.stable f t / 2 ∧
          ∀ (h : j.image (e t) = I.cl t) (a : AdelicClasses F (group F) (j.image (e t))),
            m.normalized f (e t) a = traceVolume I V t * M.value f t (relabel h a) / 2

end Langlands.Stabilization.Elliptic.SL2
