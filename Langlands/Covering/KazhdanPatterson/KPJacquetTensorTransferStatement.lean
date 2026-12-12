import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # Transfer of Jacquet modules with given linear tensor factors -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter)
open JacquetLanglands (IsEssentiallySquareIntegrable)

attribute [local instance] trivialCoefficientAction

/-- Consequences of Zou (2023), Proposition 3.10 (2), Proposition 3.4 and Remark 3.3,
for a standard Levi of the full group. A zero linear Jacquet module gives zero on the
cover. For a linear Jacquet module given by an external product of essentially
square-integrable irreducibles, nonvanishing on the cover is equivalent to triviality
of every factor's scalar character on the roots of unity of order dividing `n`.
In a metaplectic tensor realization with essentially square-integrable linear lifts
satisfying the same central condition, those lifts recover the given linear factors. -/
def KPJacquetTensorTransferStatement : Prop :=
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
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (ω : Fˣ →* ℂˣ),
      IsEssentiallySquareIntegrable π.representation →
      HasScalarCharacter π.representation GeneralLinear.scalar ω →
      (∀ ζ : rootsOfUnity n F, ω ζ = 1) →
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε,
      (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
      IsKPCharacterLift hn (K r) H c (D r) ε L.obj.representation π.representation →
      letI := T.topology
      let J := (T.normalizedJacquetFunctor B).obj π
      let Jt := (kpNormalizedJacquet (G r) (D r) hn ε B).obj L
      (Subsingleton J → Subsingleton Jt.obj) ∧
      ∀ (τ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F))
        (χ : Fin B.length → Fˣ →* ℂˣ),
        Nonempty (J.representation.Equiv (FiniteTensor.externalSmoothObject τ).representation) →
        (∀ i, (τ i).representation.IsIrreducible ∧
          IsEssentiallySquareIntegrable (τ i).representation ∧
          HasScalarCharacter (τ i).representation GeneralLinear.scalar (χ i)) →
        (Nontrivial Jt.obj ↔ ∀ i, ∀ ζ : rootsOfUnity n F, χ i ζ = 1) ∧
        ∀ (σ : ∀ i, KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
          (ρ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F))
          (ξ : Fin B.length → Fˣ →* ℂˣ),
          (∀ i, IsEssentiallySquareIntegrable (ρ i).representation ∧
            HasScalarCharacter (ρ i).representation GeneralLinear.scalar (ξ i) ∧
            (∀ ζ : rootsOfUnity n F, ξ i ζ = 1) ∧
            IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε
              (letI := (D (B.size i)).topology; (σ i).obj.representation) (ρ i).representation) →
          ∀ (ωt : Subgroup.center (G r).Extension →* ℂˣ)
            (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
              (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)),
            IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c
              m hA (fun i => D (B.size i)) hB σ ωt Jt →
            ∀ i, Nonempty ((τ i).representation.Equiv (ρ i).representation)

end Langlands.KazhdanPatterson
