import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Character detection on blockwise powers of a covered Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (HasCharacterValue IsRegularSemisimple)

attribute [local instance] trivialCoefficientAction

section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ}

/-- The product of the corrected star lifts in block coordinates, using the
cochain-one block formula for the Steinberg family. -/
noncomputable def kpLeviStar (hn : (n : F) ≠ 0)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (B : BlockShape r) (x : B.Levi F) :
    leviPreimage B ((K r).pointwiseMul (determinantTwist H c)) :=
  ⟨⟨∏ i, (kpTwistedStarMap hn (K (B.size i)) H c (x i)).left,
    B.leviEmbedding F (x ^ n)⟩, x ^ n, rfl⟩

/-- Admissibility and the local distribution character value of a genuine Levi
representation at the blockwise star lift. -/
def HasKPLeviStarValue (hn : (n : F) ≠ 0)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (V : KPGenuineLeviSmoothRep.{0, 0} ((K r).pointwiseMul (determinantTwist H c))
      D.topology ε B) (x : B.Levi F) (a : ℂ) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.t2Space F
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  haveI : LocallyCompactSpace (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
  ∃ hV : IsAdmissible V.obj.representation,
    HasCharacterValue V.obj.representation hV (kpLeviStar hn K H c B x) a

end

/-- A nonzero finite-length genuine Levi module has a nonzero character value
at a blockwise star lift with all powers regular semisimple. -/
def KPCoveredLeviStarDetectionStatement : Prop :=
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
    ∀ (r : ℕ) (B : BlockShape r), 0 < B.length →
    letI := (D r).topology
    ∀ V : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B,
      V.obj.HasFiniteLength → Nontrivial V.obj →
      ∃ (x : B.Levi F) (a : ℂ), (∀ i, IsRegularSemisimple (x i ^ n)) ∧ a ≠ 0 ∧
        HasKPLeviStarValue hn K H c (D r) ε B V x a

end Langlands.KazhdanPatterson
