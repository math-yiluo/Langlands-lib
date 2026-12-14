import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.TraceFormula.UnitTwistedOrbitalCoset

/-! Finite products of local classes in the adelic fibres. -/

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

section Product

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "V" => Langlands.Global.FinitePlace k
local notation "X" => normOneSubgroup k G
local notation "Gv" => fun v : V => PlaceGroupPoints k G (.inr v)
local notation "π" => fun (v : V) (x : X) => atPlace k G (.inr v) x

/-- Parametrize the classes meeting the level outside a large finite set by
independent choices from local lists inside it. The points retain the reference
component at infinity and at every unlisted place. -/
def SimilitudeFibreProduct {S : Finset V} (U : SimilitudeTensorLevel k G S)
    (θ : X →* X) (σ : ∀ v, Gv v →* Gv v) (p : X → Prop) (P : ∀ v, Gv v → Prop) (x : X) : Prop :=
  ∀ᶠ R : Finset V in Filter.atTop,
    (∀ v ∉ R, π v x ∈ U.level v ∧ IsTwistedCosetCondition (σ v) (π v x) (U.level v : Set _)) ∧
    ∀ b : ∀ v, SimilitudeFibreRepresentatives (σ v) (P v),
    ∃ z : (∀ v : R, Fin (b v).count) → X,
      (∀ a, p (z a) ∧ infinite k G (z a) = infinite k G x ∧
        (∀ v : R, π v (z a) = (b v).point (a v)) ∧ (∀ v ∉ R, π v (z a) = π v x)) ∧
      (∀ a c, IsTwistedConjugate ⊤ θ (z a) (z c) → a = c) ∧
      (∀ y : X, p y → (∀ v ∉ R, π v y ∈ U.level v) →
        ∃ a, IsTwistedConjugate ⊤ θ (z a) y)

end Product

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
/-- The two stable fibres admit finite product parametrizations on every sufficiently
large finite set of places. -/
def SimilitudeFiniteFibreParametrization : Prop :=
  ∀ (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (away : Bool),
    ∀ (_ : SimilitudeGlobalFiniteMatch D f φ away), ∀ _ : SimilitudeGlobalArchimedeanCharts D,
    ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    let gAt := fun v : Langlands.Global.FinitePlace k => atPlace k G (.inr v) (rational k G g)
    SimilitudeFibreProduct U (MonoidHom.id X) (fun _ => MonoidHom.id _)
      (fun x => baseFibre[g, x]) (fun v => SimilitudeStablyConjugate (gAt v)) (rationalNormOne k G g) ∧
    ∀ y : Y, upperFibre[g, y] → SimilitudeFibreProduct W θ
      (fun v => (H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inr v)))
      (fun z => upperFibre[g, z]) (fun v => IsSimilitudeStableNorm j τ l (gAt v)) y

end Langlands.BaseChange.Unitary
