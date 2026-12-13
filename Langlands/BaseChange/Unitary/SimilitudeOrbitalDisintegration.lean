import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Adelic orbital disintegration for similitude tests -/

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
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

/-- The centralizer measures correspond on an entire fibre. At rational points
one can use an identification preserving the rational subgroups. -/
def SimilitudeOrbitalTransport {A Z : Type} [Group A] [Group Z]
    [TopologicalSpace A] [TopologicalSpace Z] [IsTopologicalGroup A] [IsTopologicalGroup Z]
    [MeasurableSpace A] [MeasurableSpace Z] [BorelSpace A] [BorelSpace Z]
    (Γ : Subgroup A) (Δ : Subgroup Z) {α : A →* A} {β : Z →* Z}
    {mu : Measure A} {nu : Measure Z} (a : SimilitudeLocalOrbitalMeasures α mu)
    (b : SimilitudeLocalOrbitalMeasures β nu) (x : A) (p : Z → Prop) : Prop :=
  ∀ z, p z → ∃ e : twistedCentralizer α x ≃ₜ* twistedCentralizer β z,
    Measure.map e (a.centralizer x) = b.centralizer z ∧
    (z ∈ Δ → ∀ u : twistedCentralizer α x, u.val ∈ Γ ↔ (e u).val ∈ Δ)

/-- Compatible adelic orbital measures and the product formula for stable
sums, independently of any choice of rational trace representatives. -/
def SimilitudeOrbitalDisintegration : Prop :=
  ∀ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (awayFromPrescribed : Bool)
    (t : SimilitudeGlobalFiniteMatch D f φ awayFromPrescribed)
    (c : SimilitudeGlobalArchimedeanCharts D),
    SimilitudeDiagonalHaarComparison D d d' →
    SimilitudeArchimedeanMatch D c f φ →
    let fOne := similitudeCentralAverage k G iG d f.global
    let φOne := similitudeCentralAverage k H iH d' φ.global
    ∃ (A : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) Measure.haar)
      (B' : SimilitudeLocalOrbitalMeasures θ Measure.haar),
    ∀ g : RationalGroupPoints k G,
      IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
      ∃ (a : SimilitudeStableOrbitalSum (MonoidHom.id X) Measure.haar fOne (fun x => baseFibre[g, x]))
        (b : SimilitudeStableOrbitalSum θ Measure.haar φOne (fun y => upperFibre[g, y])),
      a.measures = A ∧ b.measures = B' ∧
      SimilitudeOrbitalTransport Γ₁ Γ₁ A A (rationalNormOne k G g) (fun x => baseFibre[g, x]) ∧
      SimilitudeOrbitalTransport Γ₁ Γσ A B' (rationalNormOne k G g) (fun y => upperFibre[g, y]) ∧
      (∀ y z : Y, upperFibre[g, y] → upperFibre[g, z] → SimilitudeSameAwayFromStabilizer D y z →
        B'.value φOne y = B'.value φOne z) ∧
      (∀ y : Y, upperFibre[g, y] → SimilitudePrescribedOrbitalFactorization D t g y a.value b.value) ∧
      (awayFromPrescribed = false → (¬ ∃ y : Y, upperFibre[g, y]) → a.value = 0 ∧ b.value = 0)

end Langlands.BaseChange.Unitary
