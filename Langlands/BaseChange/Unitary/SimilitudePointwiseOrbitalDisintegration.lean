import Langlands.BaseChange.Unitary.SimilitudeOrbitalDisintegration

/-! # Individual orbital integrals in the adelic comparison -/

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

open Filter

/-- Factor the integral on each orbit whose real component and finite tail
are fixed. The constant may depend on the retained set of places. -/
def SimilitudeOrbitalProduct {F : Type} [Field F] [NumberField F]
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (p : normOneSubgroup F J → Prop) (x : normOneSubgroup F J)
    (V : normOneSubgroup F J → ℂ)
    (L' : ∀ v : Langlands.Global.FinitePlace F, PlaceGroupPoints F J (.inr v) → ℂ)
    (R : Finset (Langlands.Global.FinitePlace F)) (C : ℂ) : Prop :=
  ∀ y, p y → infinite F J y = infinite F J x →
    (∀ v ∉ R, atPlace F J (.inr v) y = atPlace F J (.inr v) x) →
    V y = C * ∏ v ∈ R, L' v (atPlace F J (.inr v) y)

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

/-- Compatible orbital measures and individual orbital product formulas for
the ordinary and twisted fibres. -/
def SimilitudePointwiseOrbitalDisintegration : Prop :=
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
      let x := rationalNormOne k G g
      let p := fun u => baseFibre[g, u]
      let q := fun z => upperFibre[g, z]
      let V := A.value fOne
      let V' := B'.value φOne
      let L₁ := fun v => (t.baseMeasures v).value (f.atFinite v)
      let L₂ := fun v => (t.twistedMeasures v).value (φ.atFinite v)
      SimilitudeOrbitalTransport Γ₁ Γ₁ A A x p ∧ SimilitudeOrbitalTransport Γ₁ Γσ A B' x q ∧
      (∀ u w, p u → p w → IsTwistedConjugate ⊤ (MonoidHom.id X) u w → V u = V w) ∧
      (∀ y z, q y → q z → SimilitudeSameAwayFromStabilizer D y z → V' y = V' z) ∧
      (∀ᶠ R in atTop, ∃ C, SimilitudeOrbitalProduct p x V L₁ R C) ∧
      ∀ y, q y → ∀ᶠ R in atTop,
      let baseReal := infinite k G x
      let upperReal := infinite k H y
      let realAlgebra := CommAlgCat.of k (InfiniteAdeleRing k)
      let realTwist : InfiniteAdelicGroupPoints k H →* InfiniteAdelicGroupPoints k H :=
        GroupScheme.affinePointsTarget H (τ).asIso.hom realAlgebra
      let realDiagonal := GroupScheme.affinePointsTarget G j realAlgebra
      let T := Gm (Spec (CommRingCat.of k))
      ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) U.infiniteMeasure)
        (m' : SimilitudeLocalOrbitalMeasures realTwist W.infiniteMeasure)
        (c : InfiniteAdelicGroupPoints k H)
        (e : twistedCentralizer (MonoidHom.id _) baseReal ≃ₜ* twistedCentralizer realTwist upperReal),
        let C := m.value (fun z => ∫ r, f.arch (infinite k G (positivePointMap k G T iG r) * z)
          ∂similitudeDiagonalHaar k) baseReal
        let C' := m'.value (fun z => ∫ r, φ.arch (infinite k H (positivePointMap k H T iH r) * z)
          ∂similitudeDiagonalHaar k) upperReal
        c⁻¹ * realDiagonal baseReal * c = similitudeOrderedNorm realTwist l upperReal ∧
        (∀ z : twistedCentralizer (MonoidHom.id _) baseReal, c⁻¹ * realDiagonal z.val * c = (e z).val) ∧
        Measure.map e (m.centralizer baseReal) = m'.centralizer upperReal ∧ C' = C / l ∧
        SimilitudeOrbitalProduct p x V L₁ R C ∧ SimilitudeOrbitalProduct q y V' L₂ R C'

/-- Summation of the individual comparisons, including empty norm fibres. -/
def SimilitudeOrbitalDisintegrationOfPointwise : Prop :=
  SimilitudePointwiseOrbitalDisintegration D → SimilitudeOrbitalDisintegration D

end Langlands.BaseChange.Unitary
