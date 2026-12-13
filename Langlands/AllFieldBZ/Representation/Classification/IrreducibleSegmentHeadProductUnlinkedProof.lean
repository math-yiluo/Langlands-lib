import Langlands.AllFieldBZ.Representation.Classification.IrreducibleSegmentHeadProductUnlinkedStatement
import Langlands.AllFieldBZ.Representation.Classification.IrreducibleSegmentHeadPairs
import Langlands.Covering.KazhdanPatterson.OrderOneSegmentRealization
import Langlands.Covering.KazhdanPatterson.OrderOneMultisegmentProof
import Langlands.Covering.KazhdanPatterson.KPSplitSteinbergDatum
import Langlands.Covering.KazhdanPatterson.KPTwoSegmentProductProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleExchange
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointPeeling
import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReversal
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHilbertFamily
import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationProof
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.CategoryTheory GeneralLinear AllFieldBZ.LocalFieldPackage.TopologicalData
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local instance orderOnePairTopology : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier :=
  (orderOneLinearData F).topology

private theorem pair_list {α : Type*} {k : ℕ} (f : Fin k → α) (h : k = 2) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst k
  simp [List.ofFn_succ]

private theorem pair_sum {k : ℕ} (f : Fin k → ℕ) (h : k = 2) :
    f ⟨0, by omega⟩ + f ⟨1, by omega⟩ = ∑ i, f i := by
  subst k
  exact (Fin.sum_univ_two f).symm

private theorem pair_swap {r : ℕ} (B : BlockShape r) (h : B.length = 2) :
    B.adjacentSwap 0 (by omega) = Fin.revPerm := by
  ext i
  rw [Langlands.Classification.SegmentSocleCriterionAssembly.adjacentSwap_apply_val]
  change _ = i.rev.val
  rw [Fin.val_rev]
  split_ifs <;> omega

section Family
variable (hζ : (primitiveRoots 1 F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity 1 F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (c : ℤ) (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity 1 F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) 1 hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
local notation "K₁" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) 1 hn hA H 0)
local notation "G₁" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K₁ s) (determinantTwist H c))
include hH hψ

private theorem liftDatum {r : ℕ} (e : (orderOneLinearData F).SegmentProductDatum.{0,0} r) :
    ∃ (d : KPMultisegmentOrdering.{0,0} hn hA K₁ H c D ε r) (A : OrderOneMultisegmentBlocks d), orderOneMultisegmentDatum d A = e := by
  rcases e with ⟨k, Δ, hs, W⟩
  have h (i : Fin k) : ∃ δ : KPCuspidalSegment.{0,0} hn hA K₁ H c D ε, orderOneCuspidalLinear (F := F) δ = Δ i := by
    obtain ⟨p⟩ := OrderOneSegmentRealization.nonempty hζ hn hA H hH c hc ψ hψ D ε (Δ i)
    exact ⟨p.segment, p.linear⟩
  choose δ hδ using h
  have he : (fun i => orderOneCuspidalLinear (F := F) (δ i)) = Δ := funext hδ
  subst Δ
  exact ⟨⟨k, δ, hs⟩, W, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem pair_unlinked {r : ℕ} (a b : KPCuspidalSegment.{0,0} hn hA K₁ H c D ε) (hr : a.val.degree + b.val.degree = r)
    (d : KPMultisegmentOrdering.{0,0} hn hA K₁ H c D ε r) (hl : List.ofFn d.segments = [a,b])
    (ω : Subgroup.center (G₁ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{0,0} (G₁ r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P) (hi : letI := (D r).topology; P.obj.IsIrreducible) :
    ¬ (orderOneCuspidalLinear (F := F) a).IsLinked (orderOneCuspidalLinear (F := F) b) := by
  subst r
  let := (D (a.val.degree + b.val.degree)).topology
  intro h
  have hw : a.IsWeaklyLinked b := by
    rcases h.precedes_or_precedes with hp | hp
    · exact ((orderOneWeaklyPrecedes_iff a b).mpr hp).isWeaklyLinked
    · exact ((orderOneWeaklyPrecedes_iff b a).mpr hp).isWeaklyLinked.symm
        (kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε)
  have ht := KPMultisegmentOrdering.repLength_eq_two_of_isCosocleProduct_pair
    hζ H hH hn hA c hc ψ hψ D ε kpTwoSegmentProduct a b d hl hw ω P hP
  have he := (repLength_eq_one_iff.mpr hi).symm.trans ht
  norm_num at he

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types false in
include D ε in
private theorem orderOne_pairs :
    AllFieldBZ.Classification.IrreducibleSegmentHeadPairs.{0,0}
      (AllFieldBZ.LocalFieldPackage.ofField F) (orderOneLinearData F) := by
  intro r e h₂ hs hi
  obtain ⟨d, A, rfl⟩ := liftDatum hζ H hH hn hA c hc ψ hψ D ε e
  change d.length = 2 at h₂
  have h : 0 < d.length := by omega
  have hr := (pair_sum (fun i => (d.segments i).val.degree) h₂).trans d.degree_sum
  have hr' : 0 < r := hr ▸ Nat.add_pos_left (d.segments ⟨0, by omega⟩).val.degree_pos _
  have hA₀ (i : Fin d.length) : (A i).IsIrreducible := by
    obtain ⟨_, _, hi', _⟩ := hs i
    exact hi'
  obtain ⟨m, τ, ω, ht, ⟨j⟩⟩ := orderOneMultisegment_realize d h A hA₀
  let P := (kpNormalizedInduction (G₁ r) (D r) hn ε d.shape).obj τ
  let π := orderOneMultisegmentLift d A
  let := (D r).topology
  have hP : P.obj.IsIrreducible := (orderOneToLinear_isIrreducible_iff (G₁ r) (D r) ε P).mp
    (SmoothRep.isIrreducible_of_iso j.symm hi)
  have hcos : d.IsCosocleProduct ω P := Or.inl ⟨h, π,
    fun i => orderOneCuspidalHead_lift (d.segments i) (A i) (hs i), m, τ, ht, ⟨Iso.refl _⟩⟩
  refine ⟨pair_unlinked hζ H hH hn hA c hc ψ hψ D ε _ _ hr d (pair_list d.segments h₂) ω P hcos hP, ?_⟩
  have hπ (i : Fin d.length) : letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    (orderOneToLinear_isIrreducible_iff _ _ _ (π i)).mp (SmoothRep.isIrreducible_of_iso
      (orderOneLinearRoundTrip (G₁ (d.shape.size i)) (D (d.shape.size i)) ε (A i)).symm (hA₀ i))
  have calcP := kpProductCalculus kpProductAssociativity kpOneBlockProduct F 1 hζ hn hA H
    hH c hc ψ hψ D ε
  have hind : IsKPInducedProduct hn hA K₁ H c D ε d.shape h π ω P := ⟨m, τ, ht, ⟨Iso.refl _⟩⟩
  obtain ⟨_, m', τ', ht', -⟩ := hind.exists_reverse calcP hr' hπ
  obtain ⟨j'⟩ := kpIrreducibleProductCommutation F 1 hζ hn hA H hH c hc ψ hψ D ε r
    d.shape h π hπ m m' ω τ τ' ht ht' hP
  let π' := fun i : Fin d.reverse.length => π i.rev
  obtain ⟨k⟩ := orderOneMultisegment_induced_iso d.reverse h π' (fun i => hπ i.rev) m' ω τ' ht'
  let A' : OrderOneMultisegmentBlocks d.reverse := fun i => A i.rev
  let f : orderOneMultisegmentTransport d.reverse π' ≅ A' := Pi.isoMk fun i =>
    orderOneLinearRoundTrip (G₁ (d.reverse.shape.size i)) (D (d.reverse.shape.size i)) ε (A' i)
  rw [pair_swap _ h₂]
  exact ⟨j.symm ≪≫ (orderOneToLinear (G₁ r) (D r) ε).mapIso j' ≪≫ k ≪≫
    ((orderOneLinearData F).normalizedProductInductionFunctor
      (orderOneMultisegmentDatum d.reverse A').shape).mapIso f⟩
end Family
end Langlands.KazhdanPatterson

namespace Langlands.AllFieldBZ.Classification
open KazhdanPatterson
attribute [local instance] trivialCoefficientAction

theorem irreducibleSegmentHeadProductUnlinked : IrreducibleSegmentHeadProductUnlinkedStatement := by
  intro F _ _ _ _
  dsimp only
  intro r d hs hi
  have hζ : (primitiveRoots 1 F).Nonempty := ⟨1, (mem_primitiveRoots (by decide)).mpr IsPrimitiveRoot.one⟩
  have hn : ((1 : ℕ) : F) ≠ 0 := by simp
  have hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1 := fun _ => Subsingleton.elim _ _
  let H := KTheory.hilbertNormResiduePairing hζ
  let f := fun s => (KPSplitSteinbergDatum.nonempty hn hA H 0
    (fun _ _ _ => Subsingleton.elim _ _) s).some
  let ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F) := ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩
  have hp := orderOne_pairs hζ H (.inl rfl) hn hA 0 (fun s => (f s).hc) (fun s => (f s).ψ)
    (fun s => (f s).defect) (fun s => (f s).D) ε
  exact hp.unlinked d hs hi

end Langlands.AllFieldBZ.Classification
