import Langlands.BaseChange.Unitary.SimilitudeFieldRealization
import Langlands.BaseChange.Unitary.SimilitudeIsolatingTests

/-! # Isolating global tests with prescribed local components -/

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
local notation "τ" => unitGaloisAut k L G D.generator

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- Isolate a rational stable parameter with a rational norm lift by tests with
given spherical components and normalized ambient measures at the prescribed place. -/
def SimilitudeIsolatingTestsExist [IsTotallyReal L] (C : SimilitudeRealizationCharts D E) : Prop :=
  let Q := C.comparison D E
  IsField E.base.M → SimilitudeStableBaseChangeGlobalTests D →
  (∀ (m : ℕ) [NeZero m],
    UnramifiedSimilitudeRegularUnitFundamentalLemma.{0, 0, 0, 0, 0, 0, 0} (F := F) (n := m)) →
  ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G), IsNormPair E f φ →
    ∀ (g : RationalGroupPoints k G) (δ : RationalGroupPoints k H),
      IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
      IsSimilitudeStableNorm (k := k) (F := k) (AffineWeil.unit k L G) τ l g δ →
      IsSimilitudeAdelicNormClass (AffineWeil.unit k L G) τ l g (rationalNormOne k H δ) →
      ∃ A : SimilitudeIsolatingTests D g,
        Q.baseHaar = A.U.localMeasure D.v₀ ∧ Q.upperHaar = A.W.localMeasure D.v₀ ∧
        A.f.atFinite D.v₀ ∘ Q.base = ⇑f ∧ A.φ.atFinite D.v₀ ∘ Q.upper = ⇑φ

end Langlands.BaseChange.Unitary
