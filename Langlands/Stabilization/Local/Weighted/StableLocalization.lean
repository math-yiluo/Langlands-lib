import Langlands.Stabilization.Local.Weighted.SourceStability
import Langlands.Endoscopy.GeometricTransfer.CentralSupport

/-! # Stable distributions over a semisimple class on the source space -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- Stable distributions in the geometric submodule over a semisimple set. -/
def stableSourceOver (R : StableSource M) (O : Set (rationalPoints M.G)) :
    Submodule ℂ (Dist M.tests) :=
  sourceOver M O ⊓ stableDual M.tests (sourceRows M R)

/-- The parameter is constant on removal of a commuting unipotent part and
its semisimple fibres are stable classes whenever nonempty. -/
structure StableClassParameter where
  T : Type
  [topology : TopologicalSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  [hausdorff : T2Space T]
  P : OrbitParameter M.α T
  jordan : JordanParameter M.α P.value
  classes : ∀ p q, TwistedSemisimple M.α p → TwistedSemisimple M.α q →
    (P.value p = P.value q ↔ geometricConjugate M.α p q)

attribute [instance] StableClassParameter.topology StableClassParameter.zeroDim
  StableClassParameter.hausdorff

variable {M}

def StableClassParameter.fibre (D : StableClassParameter M) (c : D.T) :
    Set (rationalPoints M.G) := {s | TwistedSemisimple M.α s ∧ D.P.value s = c}

/-- The distribution after localization by a clopen subset of parameter space. -/
def StableClassParameter.localize (D : StableClassParameter M) {V : Set D.T} (hv : IsClopen V) :
    Dist M.tests →ₗ[ℂ] Dist M.tests := ((sourceTests M.d D.P).project hv).dualMap

end Langlands.Stabilization.Local.Weighted
