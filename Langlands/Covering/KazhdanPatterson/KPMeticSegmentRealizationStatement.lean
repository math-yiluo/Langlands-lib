import Langlands.Covering.KazhdanPatterson.KPMeticSegment
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityStatement

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear Classification
open NormalizedTwoCocycle.Extension (projection)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)
attribute [local instance] trivialCoefficientAction

/-- The factorwise construction supplying segment data for the comparison of products. -/
def KPMeticSegmentRealizationStatement : Prop :=
  AllFieldBZ.SegmentHeadSquareIntegrableStatement → KPMetaplecticCorrespondenceStatement →
  KPWeakLinearLiftUniquenessStatement → KPSegmentHeadCorrespondenceStatement →
  KPCuspidalLiftExponentStatement → KPTwoCuspidalProductStatement.{0} →
  KPSegmentEssentialSquareIntegrabilityStatement.{0} →
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    ∀ (r : ℕ) (P : KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε),
    KPMeticFactor (G r) (D r) ε P →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ),
      ρ.IsIrreducible → JacquetLanglands.IsEssentiallySquareIntegrable ρ →
      HasScalarCharacter ρ scalar ω → (∀ a : rootsOfUnity n F, ω a = 1) →
      (letI := (D r).topology; IsKPCharacterLift hn (K r) H c (D r) ε P.obj.representation ρ) →
      ∀ (Δ : Segment.{0,0} T) (h : r = Δ.degree)
        (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F)), IsSegmentHead T Δ π →
        ρ.Equiv (π.representation.comp (reindex (finCongr h)).toMonoidHom) →
        ∃ A : KPCuspidalSegment.{0,0} hn hA K H c D ε, KPMeticSegmentMatch hn hA K H c D ε P Δ A

end Langlands.KazhdanPatterson
