import Langlands.Endoscopy.GenericIntertwining.RescaledLineTests
import Langlands.Endoscopy.GenericIntertwining.ReflectedKernel
import Langlands.Endoscopy.GenericIntertwining.OppositeWallWeights

/-! # Adjacent line tests from geometric exchange up to positive measure factors -/

noncomputable section
open scoped Classical ComplexConjugate NNReal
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

/-- Exchange coordinates for each ordered adjacent pair after independent
positive changes of the two quotient measures. -/
def ScaledAdjacentExchanges (std : η → Parabolic G) (M K : Subgroup G)
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    (ξ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)) : Prop :=
  ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
    chamberDistance std M P Q = 1 → ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
      LeviParabolic.HasRadicalExchange K P Q (a • ξ P Q) (b • ξ Q P)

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
/-- Use the original composition law and move the factors in the adjoint
identity into the compact test embeddings. -/
theorem ScaledAdjacentExchanges.adjacentLineTests (hx : ScaledAdjacentExchanges std M K ξ)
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
  obtain ⟨u, v, hu, _, hex⟩ := hx P hp Q hq hd
  have hne : Q ≠ P := by
    rintro rfl
    simp [chamberDistance] at hd
  let c : LeviParabolic M → LeviParabolic M → ℝ≥0 := fun T _ => if T = P then u else v
  have hc₁ : 0 < c P Q := by simpa [c] using hu
  have hh : LeviParabolic.HasRadicalExchange K P Q (c P Q • ξ P Q) (c Q P • ξ Q P) := by
    simpa [c, hne] using hex
  have hadj := LeviParabolic.HasRadicalExchange.reflectedCompactPair
    (ξ := fun T U => c T U • ξ T U) hh
    (μ := RankinSelberg.normalizedCompactOpenHaar R hR) b hs
    (height P hp) (height Q hq) (hm.rescale c) (hj.rescale c) hp hq
  let W := CompactRestriction.Space R hR b
  refine ⟨W, inferInstance, inferInstance, W, inferInstance, inferInstance,
    ?_⟩
  let r := normalizingFactor std M C (frameWeightData A L wt pair cont)
  refine (SameLeviFamily.ReflectedCompactPair.dense_adjointTests (L := R) (hL := hR)
      (r := r) hadj (hm.rescale c) hp hq (height P hp) (height Q hq) ht ?_).mono ?_
  · change (separatingLevis std M P Q).ncard = 1 at hd
    obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp hd
    apply dense_univ.mono
    intro a _
    apply Eventually.frequently
    refine Eventually.of_forall fun x =>
      h.norm_adjacent wt hT (hpart.oppositeWallWeights hc P hp Q hq T hT) ?_
    intro i
    simp [Complex.mul_re, ht]
  · intro a ha
    obtain ⟨i, j, inj, adj⟩ := ha
    let σ := fun z : ℂ => t + z • fun k => (a k : ℂ)
    let X := (height P hp).picture ρ q σ
    let Y := (height Q hq).picture ρ q σ
    refine ⟨CompactTesting.scaleTest (c Q P) i, _, CompactTesting.scaleTest.injective hc₁ inj, ?_⟩
    exact adj.unscale (c P Q) (c Q P)
      (X.operator_rescale Y (fun z => J (σ z)) c)
      (Y.operator_rescale X (fun z => J (σ z)) c)

end ArthurNormalization
end Langlands.Endoscopy.GenericIntertwining
