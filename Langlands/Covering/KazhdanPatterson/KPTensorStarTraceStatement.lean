import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetectionStatement
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct

/-! # Character proportionality for a metaplectic tensor product -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (HasCharacterValue IsRegularSemisimple)

attribute [local instance] trivialCoefficientAction

/-- The character value of a full block object at a corrected star lift. -/
def HasKPBlockStarValue {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n r : ℕ} (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (V : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H c)) D.topology ε)
    (x : GeneralLinear r F) (a : ℂ) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.t2Space F
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∃ hV : IsAdmissible V.obj.representation,
    HasCharacterValue V.obj.representation hV (kpTwistedStarMap hn K H c x) a

/-- The character of a genuine metaplectic tensor product on block stars is a
fixed nonzero multiple of the product of the given block character values. -/
def KPTensorStarTraceStatement : Prop :=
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
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (σ : ∀ i, KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε),
      (∀ i, letI := (D (B.size i)).topology; (σ i).obj.IsIrreducible) →
    ∀ (ωt : Subgroup.center (G r).Extension →* ℂˣ)
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (V : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B),
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c
        m hA (fun i => D (B.size i)) hB σ ωt V →
      ∃ u : ℂ, u ≠ 0 ∧ ∀ (x : B.Levi F) (b : Fin B.length → ℂ),
        (∀ i, IsRegularSemisimple (x i ^ n)) →
        (∀ i, HasKPBlockStarValue hn (K (B.size i)) H c (D (B.size i)) ε (σ i) (x i) (b i)) →
        HasKPLeviStarValue hn K H c (D r) ε B V x (u * ∏ i, b i)

end Langlands.KazhdanPatterson
