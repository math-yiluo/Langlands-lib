import Langlands.BaseChange.Unitary.SimilitudePointwiseOrbitalDisintegration
import Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizers

/-! # Invariance of adelic orbital integrals in the regular fibres -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

open Filter

/-- Conjugacy invariance for the two transported measures, strengthened at
one finite place when the twisted orbital integrals admit a product formula. -/
def SimilitudeAdelicOrbitalInvariance : Prop :=
  ∀ {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {b : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ b) (_ : SimilitudeGlobalArchimedeanCharts D)
    (g : RationalGroupPoints k G),
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    ∀ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) Measure.haar)
      (m' : SimilitudeLocalOrbitalMeasures θ Measure.haar),
    let x := rationalNormOne k G g
    let p := fun u => baseFibre[g, u]
    let q := fun z => upperFibre[g, z]
    (∀ u, p u → SimilitudeMeasuredTransport («G» := G) («H» := G) (MonoidHom.id _)
      (MonoidHom.id _) 1 (m.centralizer x) (m.centralizer u)) →
    (∀ z, q z → SimilitudeMeasuredTransport («G» := G) («H» := H)
      (AdelicGroupPoints.map k G H j).toMonoidHom (adelicAut k τ).toMonoidHom l
      (m.centralizer x) (m'.centralizer z)) →
    (∀ (F : X → ℂ) u w, p u → p w → IsTwistedConjugate ⊤ (MonoidHom.id X) u w →
      m.value F u = m.value F w) ∧
    ∀ F : Y → ℂ,
      (∀ y z, q y → q z → IsTwistedConjugate ⊤ θ y z → m'.value F y = m'.value F z) ∧
      ∀ y z, q y → q z → SimilitudeSameAwayFromStabilizer D y z →
      let L₂ := fun v => (t.twistedMeasures v).value (φ.atFinite v)
      (∃ (R : Finset (Langlands.Global.FinitePlace k)) (C : ℂ), D.v₁ ∈ R ∧
        SimilitudeOrbitalProduct q y (m'.value F) L₂ R C) → m'.value F y = m'.value F z

end Langlands.BaseChange.Unitary
