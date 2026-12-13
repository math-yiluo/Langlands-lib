import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Geometric weights from the cohomology of a regular fibre -/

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
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

/-- A weighting identity on one fibre with an optional relation under
which orbital values must be constant. -/
def SimilitudeFibreWeight {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] (Γ : Subgroup Z) (θZ : Z →* Z) (p : Z → Prop)
    (rel : Z → Z → Prop) (weight : ℝ≥0∞ → ℂ) : Prop :=
  ∀ (mu : Measure Z) (f : Z → ℂ) (r : ContributingTwistedClasses Γ θZ f)
    (m : ∀ i, TwistedGeometricMeasures Γ θZ (r.representative i : Z) mu)
    (a : SimilitudeStableOrbitalSum θZ mu f p) (V : ℝ≥0∞),
    (∀ i, p (r.representative i : Z) →
      (m i).orbital = a.measures.quotient (r.representative i : Z) ∧ (m i).rational Set.univ = V) →
    (∀ y z : Z, p y → p z → rel y z → a.measures.value f y = a.measures.value f z) →
    (∑ i, if p (r.representative i : Z) then (m i).term f else 0) = weight V * a.value

/-- The arithmetic weighting of the ordinary and twisted stable orbital sums,
for arbitrary tests and compatible choices of volumes on a single fibre. -/
def SimilitudeGeometricWeights : Prop :=
  ∀ (g : RationalGroupPoints k G) (d : ℕ), SimilitudeNormFibreCohomology D g d →
    SimilitudeFibreWeight Γ₁ (MonoidHom.id X) (fun x => baseFibre[g, x]) (fun _ _ => False)
      (fun V => (d : ℂ) * V.toReal) ∧
    SimilitudeFibreWeight Γσ θ (fun y => upperFibre[g, y])
      (fun y z => 2 ∣ n ∧ 2 ∣ l ∧ SimilitudeSameAwayFromStabilizer D y z)
      (fun V => (d : ℂ) * V.toReal / (Nat.gcd (Nat.gcd 2 n) l : ℂ))

end Langlands.BaseChange.Unitary
