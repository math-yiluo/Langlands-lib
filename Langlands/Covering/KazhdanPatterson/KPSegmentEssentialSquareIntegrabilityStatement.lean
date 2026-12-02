import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # Essential square-integrability of the cosocle of a segment product -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory (Measure)

attribute [local instance] trivialCoefficientAction

universe u

/-- The final clause of Kaplan, Lapid and Zou, Proposition 7.2. The cosocle
`L(Δ)_ω` is essentially square-integrable modulo the centre of the actual
Kazhdan–Patterson cover, for Haar measure on that quotient. -/
def KPSegmentEssentialSquareIntegrabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε),
      let r := Δ.val.degree
      letI := (D r).topology
      letI := (D r).isTopologicalGroup
      let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
      letI : MeasurableSpace Q := borel Q
      letI : BorelSpace Q := ⟨rfl⟩
      ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ]
        (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (L : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
        IsKPSegmentHead hn hA K H c D ε Δ.val ω L →
          L.obj.IsEssentiallySquareIntegrableModuloCenter μ

end Langlands.KazhdanPatterson
