import Langlands.Endoscopy.GenericIntertwining.ReflectedKernel
import Langlands.Endoscopy.GenericIntertwining.OppositeWallWeights

/-! # Adjacent line tests from geometric exchange and Plancherel comparison -/

noncomputable section
open scoped Classical ComplexConjugate
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.Endoscopy.LocalFactor

universe u v g y

namespace ArthurNormalization

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {η : Type*}
    {M K : Subgroup G} {std : η → Parabolic G}

/-- Common and complementary coordinates for the specified pair of
quotient measures at each ordered adjacent pair of parabolics. -/
def AdjacentExchanges (std : η → Parabolic G) (M K : Subgroup G)
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    (ξ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)) : Prop :=
  ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
    chamberDistance std M P Q = 1 → LeviParabolic.HasRadicalExchange K P Q (ξ P Q) (ξ Q P)

variable [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    {ξ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {k : Kind} {n d : ℕ}
    {E : Extension F} {C : Conventions.{u,v} F E} {L : Levi k n}
    {pair : Weight n → Pair.{u,v} F E} {cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous}
    {B : Type*} [Field B] {A : Frame k n B G}
    {V : Type y} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V}
    {H : M →* Multiplicative (Fin d → ℤ)} {q : ℝ}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}

set_option maxHeartbeats 1200000 in
/-- The geometric input needs no common domain of realization for the
forward and reverse integrals. -/
theorem AdjacentExchanges.adjacentLineTests (hx : AdjacentExchanges std M K ξ)
    (h : ReflectedBlockPairs C L pair cont) (wt : Fin d → ClassicalTits.Lattice n)
    (b : InvariantPositiveForm ρ) (hs : IsSmooth ρ)
    (height : ∀ P ∈ parabolicsWithLevi std M, P.HeightData K H)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi std M)
      (unramifiedTwist ρ H q) J)
    (hj : SameLeviFamily.RealizesOn (parabolicsWithLevi std M)
      (unramifiedTwist ρ H q) ξ J)
    (hprod : SameLeviFamily.PlancherelOn (parabolicsWithLevi std M)
      (unramifiedTwist ρ H q) J (normalizingFactor std M C (frameWeightData A L wt pair cont)))
    (hpart : WeightPartition std M A L)
    (hc : ∀ P ∈ parabolicsWithLevi std M, OrientedWeights A L P.P) :
    SameLeviFamily.AdjacentLineTests.{g,y,0,max g y,max g y}
      K (parabolicsWithLevi std M) (chamberDistance std M) ρ H q J
        (normalizingFactor std M C (frameWeightData A L wt pair cont)) height := by
  intro P hp Q hq hd
  refine ⟨hprod _ hp _ hq, ?_⟩
  intro _ t ht
  let R : OpenSubgroup G := ⟨K, (height P hp).isOpen⟩
  have hR : IsCompact (R : Set G) := (height P hp).compact
  have hadj := (hx P hp Q hq hd).reflectedCompactPair
    (μ := RankinSelberg.normalizedCompactOpenHaar R hR) b hs
    (height P hp) (height Q hq) hm hj hp hq
  let W := CompactRestriction.Space R hR b
  refine ⟨W, inferInstance, inferInstance, W, inferInstance, inferInstance,
    SameLeviFamily.ReflectedCompactPair.dense_adjointTests (L := R) (hL := hR)
      hadj hm hp hq (height P hp) (height Q hq) ht ?_⟩
  change (separatingLevis std M P Q).ncard = 1 at hd
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp hd
  apply dense_univ.mono
  intro a _
  apply Eventually.frequently
  refine Eventually.of_forall fun x =>
    h.norm_adjacent wt hT (hpart.oppositeWallWeights hc P hp Q hq T hT) ?_
  intro i
  simp [Complex.mul_re, ht]

end ArthurNormalization
end Langlands.Endoscopy.GenericIntertwining
