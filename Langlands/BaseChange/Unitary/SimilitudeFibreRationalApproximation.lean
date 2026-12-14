import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! Rational representatives away from the stabilizing place. -/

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

/-- Ordinary classes have rational representatives. Twisted classes have
rational representatives away from the stabilizing place, and everywhere
unless both the rank and the extension degree are even. -/
def SimilitudeFibreRationalApproximation : Prop :=
  ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ x : X, baseFibre[g, x] → ∃ r : RationalGroupPoints k G,
      baseFibre[g, rationalNormOne k G r] ∧
      IsTwistedConjugate ⊤ (MonoidHom.id X) x (rationalNormOne k G r)) ∧
    (∀ y : Y, upperFibre[g, y] → ∃ r : RationalGroupPoints k H,
      upperFibre[g, rationalNormOne k H r] ∧
      SimilitudeSameAwayFromStabilizer D y (rationalNormOne k H r) ∧
      (IsTwistedConjugate ⊤ θ y (rationalNormOne k H r) ∨ (2 ∣ n ∧ 2 ∣ l)))

end Langlands.BaseChange.Unitary
