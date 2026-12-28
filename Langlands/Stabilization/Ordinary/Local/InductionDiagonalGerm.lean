import Langlands.Stabilization.Local.TwistedCuspidal

/-! # Ordinary Shalika projection and parabolic induction -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Twisted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Induction maps distributions over a semisimple centre into distributions
over the containing centre and commutes locally with ordinary projection. -/
def InductionDiagonalGermStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M R : SourceSpace F)
    (U : SourceLevi M R) (A : GermCentre R) (D : GermCentre M)
    (c : M.tests.Q →ₗ[ℂ] R.tests.Q), NormalizedTerm U c → D.Contains U A →
    (∀ p : U.L.regular, c.dualMap (R.tests.eval p.val) = M.tests.eval (U.L.ambient p)) ∧
    (∀ δ ∈ A.distributions, c.dualMap δ ∈ D.distributions) ∧
    ∀ᶠ δ in nearClasses R.tests A.index {A.c}, c.dualMap (A.ordinary δ) = D.ordinary (c.dualMap δ)

end Langlands.Stabilization.Ordinary.Local
