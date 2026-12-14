import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Simultaneous Haar measures on the adelic centralizers -/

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

/-- The prescribed action on points of norm one is tested after all
coefficient changes and against all conjugators of the ordered norm. -/
def SimilitudeCentralizerAction {k : Type} [Field k] [NumberField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
    (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
    (θ : AdelicGroupPoints k H →* AdelicGroupPoints k H)
    {β : normOneSubgroup k H →* normOneSubgroup k H}
    (l : ℕ) {x : normOneSubgroup k G} {y : normOneSubgroup k H}
    (e : twistedCentralizer (MonoidHom.id _) x ≃ₜ* twistedCentralizer β y) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra k S] (f : Adeles k →ₐ[k] S),
    let m := H.affinePointMap (CommAlgCat.ofHom f)
    ∀ c : H.affinePoints (CommAlgCat.of k S),
      c⁻¹ * m (j x.val) * c = m (similitudeOrderedNorm θ l y.val) →
      ∀ p : twistedCentralizer (MonoidHom.id _) x,
        c⁻¹ * m (j p.val.val) * c = m (e p).val.val

/-- Measure correspondence with rational compatibility and a prescribed action. -/
def SimilitudeMeasuredTransport {k : Type} [Field k] [NumberField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
    (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
    (θ : AdelicGroupPoints k H →* AdelicGroupPoints k H)
    {β : normOneSubgroup k H →* normOneSubgroup k H} (l : ℕ)
    {x : normOneSubgroup k G} {y : normOneSubgroup k H}
    (mu : Measure (twistedCentralizer (MonoidHom.id _) x)) (nu : Measure (twistedCentralizer β y)) : Prop :=
  ∃ e : twistedCentralizer (MonoidHom.id _) x ≃ₜ* twistedCentralizer β y,
    Measure.map e mu = nu ∧
    (y ∈ rationalNormOneSubgroup k H → ∀ p, p.val ∈ rationalNormOneSubgroup k G ↔
      (e p).val ∈ rationalNormOneSubgroup k H) ∧
    SimilitudeCentralizerAction (G := G) (H := H) j θ l e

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

/-- Simultaneous Haar choices independent of the rational parameter
used to describe each fibre. -/
def SimilitudeMeasuredCentralizers : Prop :=
  ∀ _ : SimilitudeGlobalArchimedeanCharts D,
  ∃ (mu : ∀ x : X, Measure (twistedCentralizer (MonoidHom.id _) x))
    (nu : ∀ y : Y, Measure (twistedCentralizer θ y)),
    (∀ x, (mu x).IsHaarMeasure) ∧ (∀ y, (nu y).IsHaarMeasure) ∧
    ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ x : X, IsSimilitudeAdelicStableClass g x →
      SimilitudeMeasuredTransport («G» := G) («H» := G) (MonoidHom.id _) (MonoidHom.id _)
        1 (mu (rationalNormOne k G g)) (mu x)) ∧
    (∀ y : Y, IsSimilitudeAdelicNormClass j τ l g y →
      SimilitudeMeasuredTransport («G» := G) («H» := H) (AdelicGroupPoints.map k G H j).toMonoidHom
        (adelicAut k τ).toMonoidHom l (mu (rationalNormOne k G g)) (nu y))

end Langlands.BaseChange.Unitary
