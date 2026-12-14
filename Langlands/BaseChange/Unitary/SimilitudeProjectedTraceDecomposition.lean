import Langlands.BaseChange.Unitary.SimilitudeFieldRealization
import Langlands.BaseChange.Unitary.SimilitudeProjectedTracePair

/-! # Decomposition into normalized projected trace functionals -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Shimura (CompactOpenLevel)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped BigOperators CategoryTheory.MonObj CompactlySupported ENNReal NNReal Topology

namespace Langlands.BaseChange.Unitary
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "τ" => unitGaloisAut k L G D.generator

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- The two integrated operator traces admit a common expansion into projected
functionals with normalized finite spectral expansions at the chosen levels. -/
def SimilitudeProjectedTraceDecomposition [IsTotallyReal L]
    (C : SimilitudeRealizationCharts D E) : Prop :=
  let Q := C.comparison D E
  IsField E.base.M → SimilitudeStableBaseChangeGlobalTests D →
  ∀ (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) (hσ : Continuous E.action),
    SimilitudeHyperspecialElementaryPairs E JF JL hσ →
    ∀ (g : RationalGroupPoints k G) (A : SimilitudeIsolatingTests D g),
      Q.baseHaar = A.U.localMeasure D.v₀ → Q.upperHaar = A.W.localMeasure D.v₀ →
      ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G),
        f ∈ Hecke.TestFunction.biInvariant JF.subgroup JF.subgroup →
        φ ∈ Hecke.TestFunction.biInvariant JL.subgroup JL.subgroup →
        A.f.atFinite D.v₀ ∘ Q.base = ⇑f → A.φ.atFinite D.v₀ ∘ Q.upper = ⇑φ →
        ∃ (I : Type) (P : I → SimilitudeProjectedTracePair D E),
          (∀ i, (P i).JF = JF ∧ (P i).JL = JL) ∧
          HasSum (fun i => (P i).traceF f)
            (operatorTrace (similitudeIntegratedAction k G iG A.d A.f.global)) ∧
          HasSum (fun i => (P i).traceL φ)
            (operatorTrace ((similitudeIntegratedAction k H iH A.d' A.φ.global).comp
              (similitudeTwistAction k H iH A.σ)))

end Langlands.BaseChange.Unitary
