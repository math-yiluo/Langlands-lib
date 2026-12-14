import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.TraceFormula.AdelicLocalTwistTransport

/-! Closedness and local detection of orbits in the stable fibres. -/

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

/-- On each stable fibre, full adelic orbits are closed and local conjugacy
at every place detects conjugacy by a norm-one adele. -/
def SimilitudeFibreOrbitLocalGlobal : Prop :=
  ∀ (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (away : Bool),
    ∀ (_ : SimilitudeGlobalFiniteMatch D f φ away),
    ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ x : X, baseFibre[g, x] →
      IsClosed (TwistedOrbit (adelicAut k (1 : Aut G)) x.val) ∧
      ∀ z : X, IsTwistedConjugate ⊤ (MonoidHom.id X) x z ↔
        ∀ v, IsTwistedConjugate ⊤ (MonoidHom.id _) (atPlace k G v x) (atPlace k G v z)) ∧
    (∀ y : Y, upperFibre[g, y] →
      IsClosed (TwistedOrbit (adelicAut k τ) y.val) ∧
      ∀ z : Y, IsTwistedConjugate ⊤ θ y z ↔
        ∀ v, IsTwistedConjugate ⊤ ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k v))
          (atPlace k H v y) (atPlace k H v z))

end Langlands.BaseChange.Unitary
