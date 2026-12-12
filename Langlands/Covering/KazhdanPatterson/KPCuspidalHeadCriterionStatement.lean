import Langlands.Covering.KazhdanPatterson.KPHeadMaximalJacquetLiftStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement

/-! # Reduction of the cuspidality criterion for lifts of segment heads -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

/-- The maximal Jacquet formula for lifts and the scalar character formula for segment
heads imply the two cuspidality assertions of Zou, Proposition 3.16 (1). -/
def KPCuspidalHeadCriterionStatement : Prop :=
  KPHeadMaximalJacquetLiftStatement → AllFieldBZ.SegmentHeadSquareIntegrableStatement →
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
    -- Genuine irreducible essentially square-integrable representations of the cover of `GL_r`.
    let CoverSquareIntegrable (r : ℕ)
        (L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε) : Prop :=
      letI := (D r).topology
      letI := (D r).isTopologicalGroup
      let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
      letI : MeasurableSpace Q := borel Q
      letI : BorelSpace Q := ⟨rfl⟩
      L.obj.IsIrreducible ∧
        ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ
    ∀ (Δ : Segment.{0, 0} T)
      (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ.rank)),
        Δ.base.IsRepresentedBy A →
      ∀ ωρ : Fˣ →* ℂˣ, HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ →
      ∀ π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F), IsSegmentHead T Δ π →
      ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π.representation GeneralLinear.scalar ω →
        (∀ ζ : rootsOfUnity n F, ω ζ = 1) →
      let s := orderOf (ωρ.comp (rootsOfUnity n F).subtype)
      -- Part 1: lifts of cuspidal representations.
      (letI := (D Δ.degree).topology
       ∀ L : KPGenuineSmoothRep.{0, 0} (G Δ.degree) (D Δ.degree).topology ε,
        L.obj.IsIrreducible →
        IsKPQuasicuspidal (G Δ.degree) (D Δ.degree) hn L.obj.representation →
        IsKPCharacterLift hn (K Δ.degree) H c (D Δ.degree) ε L.obj.representation
          π.representation →
        s = Δ.length) ∧
      (letI := (D Δ.degree).topology
       s = Δ.length →
        ∀ L : KPGenuineSmoothRep.{0, 0} (G Δ.degree) (D Δ.degree).topology ε,
          CoverSquareIntegrable Δ.degree L →
          IsKPCharacterLift hn (K Δ.degree) H c (D Δ.degree) ε L.obj.representation
            π.representation →
          IsKPQuasicuspidal (G Δ.degree) (D Δ.degree) hn L.obj.representation)

end Langlands.KazhdanPatterson
