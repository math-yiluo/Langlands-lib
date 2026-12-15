import Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizers

/-! # Orbital measures for the two adelic norm-one groups -/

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
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom

/-- Quotient measures for all points of the two norm-one groups with the
prescribed action on centralizers in both regular fibres. -/
def SimilitudeAdelicOrbitalMeasures : Prop :=
  ∀ (_ : SimilitudeTraceNormalization k G iG) (_ : SimilitudeTraceNormalization k H iH)
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {b : Bool},
    SimilitudeGlobalFiniteMatch D f φ b → SimilitudeGlobalArchimedeanCharts D →
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) Measure.haar)
      (m' : SimilitudeLocalOrbitalMeasures θ Measure.haar),
    ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ x : X, IsSimilitudeAdelicStableClass g x →
      SimilitudeMeasuredTransport («G» := G) («H» := G) (MonoidHom.id _) (MonoidHom.id _)
        1 (m.centralizer (rationalNormOne k G g)) (m.centralizer x)) ∧
    (∀ y : Y, IsSimilitudeAdelicNormClass j τ l g y →
      SimilitudeMeasuredTransport («G» := G) («H» := H) (AdelicGroupPoints.map k G H j).toMonoidHom
        (adelicAut k τ).toMonoidHom l (m.centralizer (rationalNormOne k G g)) (m'.centralizer y))

end Langlands.BaseChange.Unitary
