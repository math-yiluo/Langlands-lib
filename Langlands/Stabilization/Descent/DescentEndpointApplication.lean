import Langlands.Stabilization.Descent.DescentEndpointIdentity
import Langlands.Stabilization.Descent.DescentEndpointCharts
import Langlands.Stabilization.Descent.DescentEndpointRestricted
import Langlands.Stabilization.Descent.DescentWeak

/-! # The VI.5.8 comparison at a selected occurrence -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
namespace Langlands.Stabilization.Descent

open Langlands.Global GeometricCoefficients GeometricCoefficients.System.Parameters
open StableParameters DescentMarking DescentRefinement DescentComparison DescentCorrection
open Nonstandard DescentRank Endoscopy.Nonstandard
open scoped Classical

universe u v z s

namespace DescentEndpoint

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Use the common measured models on inner occurrences. -/
def models (M N : Presentations.{u}) (X : Triplet F) : Presentations.{u} :=
  if X.QuasiSplitInner then N else M

/-- The geometric conclusions required of the actual row of the two charts. -/
def Evidence (J : CommonCharts.{u}) {A : Input F V} (P : A.Parameters)
    (p : Pair P.source) {G H : Pinned F} (T : Triple G H) : Prop :=
  (A.X.QuasiSplitInner → J.uses T V ∧ Identity T) ∧
  (¬ A.X.QuasiSplitInner → Weak T A.X.dimSC ∧
    (A.X.Particular → 0 < A.X.dimSC ∧ DescentStrict.Geometry P p T))

/-- Coverings with row evidence on the four-condition locus. -/
def ChartData (M N : Presentations.{u}) (J : CommonCharts.{u})
    {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)
    (L : P.SplitModels D) (K : P.Characters) (i : S.I) : Prop :=
  ∀ k, Needed S i k → ∀ x, P.DescentLocus R D L K k x → x ∉ (P.data k).exceptional →
  ∃ H : ∀ j, Chambers (P.data j).source,
    let E : Expansion.{u} F V := ⟨S, P, R, D, k, H⟩
    ∃ T : E.Torus, (∀ j, ContinuousWeyl (P.data j).source) ∧ E.FiniteClasses x ∧
      CoveringApplication.Principal E ∧
      ∀ p ∈ (H k).fibre x, ∀ f : (S.input k).ordinary.Q,
        ∃ B : Data.{u,v,u,z} T p, B.Geometry ∧ Arithmetic B f ∧
          Charts.{u,v,z,s} B f (models M N (S.input k).X)
            (fun _ _ r => Evidence J (P.data k) p r.T)

/-- Inputs for the endpoint, covering, and restricted triangular steps. -/
def ApplicationInputs : Prop :=
  RestrictedInputs.{u,v,u,z,u} ∧ DescentEndpointRestrictedStatement.{u,v,u,z,u} ∧
  DescentRankStatement ∧ NonstandardBoundStatement ∧ DescentStrictStatement ∧
  DescentRankSubstitutionStatement.{u} ∧ DescentWeakStatement.{u} ∧
  DescentEndpointChartsStatement.{u,v,z,s} ∧ NonstandardScalarIdentityStatement.{u} ∧
  NonstandardSubstitutionStatement.{u} ∧ CoveringCentralizerStatement.{u,s} ∧
  CoveringChartStatement.{u} ∧ CoveringGermStatement.{u} ∧ Local.NonstandardGermStatement ∧
  CoveringSpecializationStatement.{u,s,0} ∧ CoveringSpecializationStatement.{u,s,v} ∧
  CoveringStableStatement.{u,s} ∧ DescentIdentityStatement.{u} ∧
  CoveringEndoscopicStatement.{0} ∧ Coefficient.ArthurKottwitzCoefficientStatement.{0} ∧
  CoveringLeviRatioStatement ∧ CoveringUnipotentStatement.{0,0,0} ∧
  CoveringSplittingStatement ∧ CoveringTraceStatement.{0,0,0}

end DescentEndpoint

open DescentEndpoint

/-- Apply the weak or strict bound only on the chosen non-inner occurrence.
All inner comparisons use the common measured models. -/
def DescentEndpointApplicationStatement : Prop :=
  ApplicationInputs.{u,v,z,s} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (M N : Presentations.{u}) (J : CommonCharts.{u}) {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.SplitModels D)
    (K : P.Characters) (i : S.I), J.Realizes N → P.RootComparison R →
    InnerExclusion (S := S) → P.SupportData R D L K →
    (¬ (S.input i).X.QuasiSplitInner → M.Below (limit (S.input i).X)) →
    ChartData.{u,v,z,s} M N J P R D L K i →
    OnLocus.{u,v,u,z,u} P R D L K i ∧
    ∀ x, (R i).Good x → x ∉ (P.data i).exceptional → P.AE i x = (P.data i).invariant x

end Langlands.Stabilization.Descent
