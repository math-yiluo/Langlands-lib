import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! Uniqueness of integral classes in the stable fibres almost everywhere. -/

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
local notation "Y" => normOneSubgroup k H
/-- The level meets at most one class of the fibre at almost all finite places. -/
def SimilitudeFibreLevelUniqueness : Prop :=
  ∀ (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (away : Bool),
    ∀ (_ : SimilitudeGlobalFiniteMatch D f φ away),
    ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ᶠ v : Langlands.Global.FinitePlace k in Filter.cofinite,
      ∀ z ∈ U.level v, SimilitudeStablyConjugate (k := k) (F := FiniteCompletion k v)
        (atPlace k G (.inr v) (rational k G g)) z →
        IsTwistedConjugate ⊤ (MonoidHom.id _) (atPlace k G (.inr v) (rational k G g)) z) ∧
    (∀ y : Y, IsSimilitudeAdelicNormClass (k := k) j τ l g y →
      ∀ᶠ v : Langlands.Global.FinitePlace k in Filter.cofinite,
      ∀ z ∈ W.level v, IsSimilitudeStableNorm (k := k) (F := FiniteCompletion k v) j τ l
        (atPlace k G (.inr v) (rational k G g)) z →
        IsTwistedConjugate ⊤ ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inr v)))
          (atPlace k H (.inr v) y) z)

end Langlands.BaseChange.Unitary
