import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
/-! # Finite orbital normalization of a regular rational parameter -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Global.PositiveRealTorus Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped BigOperators CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "V" => Langlands.Global.FinitePlace k
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

/-- Fix the representatives before enlarging the retained set. A matching
measure system with normalized stable sums can be chosen for each enlargement. -/
def SimilitudeFiniteNormalization : Prop :=
  SimilitudeTraceNormalization k G iG →
  ∀ {S : Finset V} {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {away : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ away) (g : RationalGroupPoints k G),
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    let gAt := fun v : V => atPlace k G (.inr v) (rational k G g)
    let twistAt := fun v : V =>
      GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))
    ∃ (a : ∀ v, SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate (gAt v)))
      (b : ∀ v, SimilitudeFibreRepresentatives (twistAt v) (IsSimilitudeStableNorm j τ l (gAt v)))
      (R₀ : Finset V), S ⊆ R₀ ∧ ∀ R : Finset V, R₀ ⊆ R →
      ∃ t' : SimilitudeGlobalFiniteMatch D f φ away,
        let baseSum := fun v => ∑ s, (t'.baseMeasures v).value (f.atFinite v) ((a v).point s)
        let twistedSum := fun v => ∑ s, (t'.twistedMeasures v).value (φ.atFinite v) ((b v).point s)
        (∀ v ∈ R, t'.baseMeasures v = t.baseMeasures v ∧ t'.twistedMeasures v = t.twistedMeasures v) ∧
        (∀ v ≠ D.v₀, baseSum v = twistedSum v) ∧
        (∀ v ∉ R, baseSum v = 1 ∧ twistedSum v = 1)

end Global

end Langlands.BaseChange.Unitary
