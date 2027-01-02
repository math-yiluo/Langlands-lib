import Langlands.Stabilization.Descent.DescentEndpointApplication
import Langlands.Stabilization.Descent.DescentEndpointPlaces

/-! # The geometric input of the simultaneous host step -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
namespace Langlands.Stabilization.Descent

open Langlands.Global GeometricCoefficients GeometricCoefficients.System.Parameters
open DescentSpectral DescentSimultaneous Nonstandard Spectral Spectral.Theorem
open scoped Classical

universe v w v' w' u r a b s t z

namespace DescentEndpoint

/-- At each actual level, use its chosen occurrence and parameters with
the same outside-place data as in the enlargement. -/
def ChartLevels {F : Type} [Field F] [NumberField F] (C : Host.{v,w,v',w',u,r} F)
    (R : Levels C) (M N : Presentations.{r}) (J : CommonCharts.{r}) : Prop :=
  ∀ V hr, let B := C.level V hr
    ∃ (D : B.P.Centralizers) (L : B.P.SplitModels D) (K : B.P.Characters),
      B.P.RootComparison (R V hr) ∧ InnerExclusion (S := B.C) ∧
      Nonempty (B.P.SupportData (R V hr) D L K) ∧
      ChartData.{r,a,b,s} M N J B.P (R V hr) D L K B.j

end DescentEndpoint

open DescentEndpoint

/-- Choose the inner models before the host induction. At a host the
only cost input is the exclusive endpoint prescribed by VI.5.8. -/
def DescentEndpointHostStatement : Prop :=
  DescentEndpointIdentityStatement.{r} → ApplicationInputs.{r,a,b,s} →
  DescentEndpointApplicationStatement.{r,a,b,s} → SplittingDiscrepancy.{0,0} →
  DescentResidualStatement.{r} → DescentEndpointPlacesStatement.{v,w,v',w',u,r} →
  ∀ (M : Presentations.{r}) (J : CommonCharts.{r}), ∃ N : Presentations.{r},
    J.Realizes N ∧
    ∀ {F : Type} [Field F] [NumberField F] (H : Hosts.{v,w,v',w',u,r})
      (C : Host.{v,w,v',w',u,r} F) (R : Levels C),
      M.Below (DescentRank.limit C.X) → H.Prior C.X → Localization C →
      (¬ C.X.QuasiSplitInner → Enlargement H C R) →
      (¬ C.X.QuasiSplitInner → ChartLevels.{v,w,v',w',u,r,a,b,s} C R M N J) →
      (¬ C.X.QuasiSplitInner → GoodComparison C R) ∧
      (∀ V hr, let B := C.level V hr
        DescentResidual.Reduction B.P B.j) ∧
      C.FiniteResidual ∧ C.Reduced ∧
      ((∀ h : C.Reduced, C.FiniteResidual → Situation.Inputs.{v,w,v',w',u,r,t,z} (C.situation h)) →
        Host.Premises.{v,w,v',w',u,r,t,z} C)

end Langlands.Stabilization.Descent
