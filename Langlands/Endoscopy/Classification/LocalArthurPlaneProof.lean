import Langlands.Endoscopy.Classification.LocalArthurPlane
import Langlands.Endoscopy.Classification.LocalAubertRangeProof
import Langlands.Endoscopy.Classification.LocalBoundaryProof
import Langlands.Endoscopy.Packet.ComponentProjection
import Langlands.Endoscopy.Packet.FiberPairs

/-! # The co-tempered calculation at the Arthur plane of SO₃ -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Index Langlands.Weil.Local PacketTable.AubertFamily
open scoped Classical

universe u v w i g r o a l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The summands of a parameter with a single block. -/
theorem single_block {P : ECR.Parameter.{u,v,w,i} B.C} {b : B.C.Block}
    (hb : P.blocks = {b}) : P.bad = 0 ∧ Fintype.card P.I = 1 ∧ ∀ j, P.block j = b := by
  have hc := congrArg Multiset.card hb
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.card_add, Multiset.card_map,
    Multiset.card_singleton, Finset.card_val, Finset.card_univ] at hc
  refine ⟨Multiset.card_eq_zero.mp (by omega), by omega, fun j => ?_⟩
  have hm : P.block j ∈ P.blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))))
  rw [hb] at hm
  exact Multiset.mem_singleton.mp hm

/-- The summands of a parameter without blocks. -/
theorem no_block {P : ECR.Parameter.{u,v,w,i} B.C} (hb : P.blocks = 0) :
    P.bad = 0 ∧ Fintype.card P.I = 0 := by
  have hc := congrArg Multiset.card hb
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.card_add, Multiset.card_map,
    Multiset.card_zero, Finset.card_val, Finset.card_univ] at hc
  exact ⟨Multiset.card_eq_zero.mp (by omega), by omega⟩

theorem planeBlock_two {P : ECR.Parameter.{u,v,w,i} B.C} {b : B.C.Block}
    (hb : P.blocks = {b}) (hl : B.C.lDim b = 1) (ha : B.C.arthurDim b = 2)
    (hi : B.pointIndex P.group = (B.C.kind P.group).index) : B.PlaneBlock P 2 := by
  obtain ⟨hbad, hcard, hblock⟩ := B.single_block hb
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have huniv : (Finset.univ : Finset P.I) = {j₀} := by
    ext k
    simp [hj₀ k]
  have hs (s : A P.I) : s = 0 ∨ s = z P.I := by
    have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h01 (s j₀) with h | h
    · left
      funext k
      rw [hj₀ k, h]
      rfl
    · right
      funext k
      rw [hj₀ k, h]
      rfl
  refine ⟨?_, hbad, by rw [hcard], fun j => ⟨by rw [hblock j, hl], by rw [hblock j, ha]⟩,
    ?_, hs, ?_, ?_⟩
  · rw [hb]
    simp [ECR.Catalog.dimension, ECR.Catalog.dim, hl, ha]
  · unfold ECR.Parameter.sArthur
    rw [Finset.filter_true_of_mem (fun j _ => by rw [hblock j, ha]; exact even_two), huniv,
      Finset.sum_singleton]
    funext k
    simp [e, z, hj₀ k]
  · intro s
    rcases hs s with rfl | rfl
    · exact map_zero _
    · exact P.family.central_zero
  · rw [if_neg (by norm_num)]
    exact hi

theorem planeBlock_zero {P : ECR.Parameter.{u,v,w,i} B.C} (hb : P.blocks = 0)
    (hi : B.pointIndex P.group = 1) : B.PlaneBlock P 0 := by
  obtain ⟨hbad, hcard⟩ := B.no_block hb
  have he : IsEmpty P.I := Fintype.card_eq_zero_iff.mp hcard
  have hs (s : A P.I) : s = 0 := funext fun k => isEmptyElim k
  refine ⟨?_, hbad, by rw [hcard], fun j => isEmptyElim j, funext fun k => isEmptyElim k,
    fun s => .inl (hs s), fun s => by rw [hs s, map_zero], ?_⟩
  · rw [hb]
    rfl
  · rw [if_pos rfl]
    exact hi

/-- The zero-dimensional groups have trivial component quotient. -/
theorem pointIndex_of_degree_zero (hB : B.TrivialEndpoint) (H : B.C.G)
    (h0 : (B.index H).degree = 0) : B.pointIndex H = 1 := by
  by_cases hk : B.C.kind H = .evenO
  · have hs : B.index H = Index.splitEven 0 := by
      rw [B.kind] at hk
      revert hk h0
      generalize B.index H = G
      intro h0 hk
      cases G with
      | evenO n η v =>
        have hn : n = 0 := by
          simp only [Index.degree] at h0
          omega
        subst hn
        obtain rfl := v rfl
        rfl
      | _ => cases hk
    have := hB H hs
    rw [pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    intro x
    rw [Subsingleton.elim x 1]
    exact Subgroup.one_mem _
  · rw [pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    exact B.Y.connected H hk

/-- A non-tempered presented key of degree two has a single block of type `(1,2)`. -/
theorem blocks_of_degree_two {x : Key K} (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hd : x.G.degree = 2) :
    ∃ b, (B.P x).blocks = {b} ∧ B.C.lDim b = 1 ∧ B.C.arthurDim b = 2 := by
  have hdim : B.C.dimension (B.P x).blocks = 2 := (B.degree x).trans hd
  obtain ⟨b, hb, hne⟩ : ∃ b ∈ (B.P x).blocks, B.C.arthurDim b ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    exact ht (hp.2.mpr hcon)
  obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hb
  rw [hM] at hdim
  unfold ECR.Catalog.dimension at hdim
  rw [Multiset.map_cons, Multiset.sum_cons] at hdim
  have hl := B.C.lPos b
  have ha := B.C.arthurPos b
  have h2 : 2 ≤ B.C.arthurDim b := by omega
  have hdb : 2 ≤ B.C.dim b := by
    unfold ECR.Catalog.dim
    nlinarith
  have hsum : (M.map B.C.dim).sum = 0 := by omega
  have hdb2 : B.C.dim b = 2 := by omega
  have hM0 : M = 0 := by
    rw [Multiset.sum_eq_zero_iff] at hsum
    refine Multiset.eq_zero_of_forall_notMem fun c hc => ?_
    have h0 := hsum _ (Multiset.mem_map_of_mem _ hc)
    unfold ECR.Catalog.dim at h0
    have := Nat.mul_pos (B.C.lPos c) (B.C.arthurPos c)
    omega
  unfold ECR.Catalog.dim at hdb2
  have hl1 : B.C.lDim b = 1 := by
    by_contra hne1
    have : 2 ≤ B.C.lDim b := by omega
    nlinarith
  refine ⟨b, by rw [hM, hM0]; rfl, hl1, ?_⟩
  rw [hl1, one_mul] at hdb2
  exact hdb2

/-- A side over a single block of type `(1,2)`. -/
theorem side_two {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M) {b : B.C.Block}
    (hM : M = {b}) (hl : B.C.lDim b = 1) (ha : B.C.arthurDim b = 2) :
    d.key.G.degree = 2 ∧ B.PlaneBlock d.factor.param 2 := by
  have hblocks : d.factor.param.blocks = {B.C.twist d.factor.eta b} := by
    subst hM
    rw [d.factor.twisted, Multiset.map_singleton]
  have hdim := B.twist_dim d.factor.eta d.factor.isCharacter b
  have har := B.twist_arthur d.factor.eta d.factor.isCharacter b
  have ha' : B.C.arthurDim (B.C.twist d.factor.eta b) = 2 := har.trans ha
  have hl' : B.C.lDim (B.C.twist d.factor.eta b) = 1 := by
    unfold ECR.Catalog.dim at hdim
    rw [ha', hl, ha] at hdim
    omega
  have hdeg : d.key.G.degree = 2 := by
    rw [← B.degree d.key, d.eq, hblocks]
    simp [ECR.Catalog.dimension, ECR.Catalog.dim, hl', ha']
  refine ⟨hdeg, B.planeBlock_two hblocks hl' ha' ?_⟩
  have hg : d.factor.param.group = (B.P d.key).group := congrArg ECR.Parameter.group d.eq.symm
  rw [hg]
  exact B.components _ (by rw [B.group_eq]; omega)

/-- A side without blocks. -/
theorem side_zero (hB : B.TrivialEndpoint) {x : Key K} {M : Multiset B.C.Block}
    (d : B.Side x M) (hM : M = 0) :
    d.key.G.degree = 0 ∧ B.PlaneBlock d.factor.param 0 := by
  have hblocks : d.factor.param.blocks = 0 := by
    subst hM
    rw [d.factor.twisted, Multiset.map_zero]
  have hdeg : d.key.G.degree = 0 := by
    rw [← B.degree d.key, d.eq, hblocks]
    rfl
  refine ⟨hdeg, B.planeBlock_zero hblocks ?_⟩
  have hg : d.factor.param.group = (B.P d.key).group := congrArg ECR.Parameter.group d.eq.symm
  rw [hg]
  exact B.pointIndex_of_degree_zero hB _ (by rw [B.group_eq]; exact hdeg)

/-- The sum with the actual index when all component characters are evaluated at zero. -/
theorem pointDistribution_eq {P : ECR.Parameter.{u,v,w,i} B.C}
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (hq : ∀ s, P.family.centralRelations.mkQ s = 0) (s : A P.I) (f : B.S.Test P.group) :
    B.pointDistribution P π s f = (↑(B.pointIndex P.group) : ℂ)⁻¹ * B.rawTrace π f := by
  unfold pointDistribution rawTrace
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq, AddChar.map_zero_eq_one, one_mul]

theorem PlaneBlock.mkQ {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {n : ℕ} (h : B.PlaneBlock P n) :
    ∀ s, P.family.centralRelations.mkQ s = 0 := by
  obtain ⟨-, -, -, -, -, -, hq, -⟩ := h
  exact hq

theorem PlaneBlock.sArthur {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {n : ℕ} (h : B.PlaneBlock P n) :
    P.sArthur = z P.I := by
  obtain ⟨-, -, -, -, hs, -⟩ := h
  exact hs

/-- At zero a single block lies on the positive side, at the nonzero element on the
negative side. -/
theorem plus_minus {P : ECR.Parameter.{u,v,w,i} B.C} (hP : B.PlaneBlock P 2) (s : A P.I) :
    (s = 0 → P.plus s = P.blocks ∧ P.minus s = 0) ∧
      (s ≠ 0 → P.plus s = 0 ∧ P.minus s = P.blocks) := by
  obtain ⟨-, hbad, -, -, -, hs, -, -⟩ := hP
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · subst h0
    have ht : (Finset.univ.filter fun j => (0 : A P.I) j = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => rfl
    have hf : (Finset.univ.filter fun j => (0 : A P.I) j ≠ 0) = ∅ :=
      Finset.filter_false_of_mem fun j _ h => h rfl
    refine ⟨?_, ?_⟩
    · simp only [ECR.Parameter.plus, ECR.Parameter.blocks, ECR.Catalog.expand, ht]
    · simp only [ECR.Parameter.minus, hf, Finset.empty_val, Multiset.map_zero]
  · have hj : ∀ j, s j ≠ 0 := fun j => by
      rw [(hs s).resolve_left h0]
      exact one_ne_zero
    have ht : (Finset.univ.filter fun j => s j ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hj j
    have hf : (Finset.univ.filter fun j => s j = 0) = ∅ :=
      Finset.filter_false_of_mem fun j _ h => hj j h
    refine ⟨?_, ?_⟩
    · simp only [ECR.Parameter.plus, hf, hbad, Finset.empty_val, Multiset.map_zero, add_zero]
    · simp only [ECR.Parameter.minus, ECR.Parameter.blocks, ECR.Catalog.expand, ht, hbad,
        Multiset.map_zero, add_zero, zero_add]

end PacketTable

/-- A weight string of length two consists of one dual pair. -/
theorem InfinitesimalData.beta_single {C : ECR.Catalog.{u,v,w}} (R : InfinitesimalData.{u,v,w,l} C)
    {M : Multiset C.Block} {b : C.Block} (hM : M = {b}) {d : ℕ} (hd : d = 2)
    (S : WeightString R.dual d) (hS : R.classes b = S.classes) : R.beta M = -1 := by
  subst hM hd
  have hm : S.middle = 0 := dif_pos even_two
  unfold InfinitesimalData.beta
  rw [Multiset.singleton_bind, hS, S.classes_eq, hm,
    Parameter.DualPairs.pairCount_add R.invol (Multiset.map_zero _) S.lower, S.card_lower]
  simp [Parameter.DualPairs.pairCount]

/-- The Aubert interchange is an involution on classes. -/
theorem swapClass_swapClass {V : Type u} [Group V] [TopologicalSpace V] {N : ℕ}
    (c : Parameter.AClass Parameter.LocalKind.nonarchimedean V N) :
    Parameter.swapClass (Parameter.swapClass c) = c := by
  induction c using Quotient.inductionOn
  rfl

namespace LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)

/-- The ambient parameter of the Arthur plane is a single block of type `(1,2)` in
a group with connected points. -/
theorem arthur_block :
    let x : Key (W := W) none := (oddSO 1).key (plane W true)
    let B := L.table none
    ∃ b, (B.P x).blocks = {b} ∧ B.C.lDim b = 1 ∧ B.C.arthurDim b = 2 ∧
      B.C.kind (B.P x).group = .oddSO ∧
      B.pointIndex (B.P x).group = 1 ∧ B.PlaneBlock (B.P x) 2 := by
  intro x B
  obtain ⟨b, hb, hl, ha⟩ :=
    B.blocks_of_degree_two (L.presents none x) (arthur_not_tempered W) rfl
  have hk : B.C.kind (B.P x).group = .oddSO := by
    rw [B.kind, B.group_eq]
    rfl
  have hi : B.pointIndex (B.P x).group = 1 := by
    rw [PacketTable.pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    exact B.Y.connected _ (by rw [hk]; exact nofun)
  exact ⟨b, hb, hl, ha, hk, hi, B.planeBlock_two hb hl ha (by rw [hi, hk]; rfl)⟩

theorem arthurShape (hB : (L.table none).TrivialEndpoint) : L.ArthurShape := by
  obtain ⟨b, hb, hl, ha, -, hi, hP⟩ := L.arthur_block
  unfold ArthurShape
  intro x B D
  refine ⟨hP, hi, fun j s => ?_, fun s => ?_⟩
  · show (B.packet x).pairing j _ = 1
    rw [hP.mkQ s]
    exact AddChar.map_zero_eq_one _
  · obtain ⟨hz, hnz⟩ := B.plus_minus hP s
    dsimp only
    by_cases h0 : s = 0
    · obtain ⟨hp, hm⟩ := hz h0
      rw [if_pos h0, if_pos h0]
      obtain ⟨d1, p1⟩ := B.side_two (D.choice x s).pos (hp.trans hb) hl ha
      obtain ⟨d2, p2⟩ := B.side_zero hB (D.choice x s).neg hm
      exact ⟨d1, d2, p1, p2⟩
    · obtain ⟨hp, hm⟩ := hnz h0
      rw [if_neg h0, if_neg h0]
      obtain ⟨d1, p1⟩ := B.side_zero hB (D.choice x s).pos hp
      obtain ⟨d2, p2⟩ := B.side_two (D.choice x s).neg (hm.trans hb) hl ha
      exact ⟨d1, d2, p1, p2⟩

theorem arthurSigns : L.ArthurSigns.{u,v,w,i,g,r,o,a,l} := by
  obtain ⟨b, hb, -, ha, -, -, hP⟩ := L.arthur_block
  unfold ArthurSigns
  intro x B R X J
  obtain ⟨-, hcard, hblock⟩ := B.single_block hb
  obtain ⟨j₀, -⟩ := Fintype.card_eq_one_iff.mp hcard
  have hbeta : R.beta (B.P x).blocks = -1 :=
    R.beta_single hb (by rw [hblock j₀, ha]) (X.weights j₀) (by rw [← hblock j₀]; exact X.good j₀)
  refine ⟨Subtype.ext ?_, hbeta, ?_⟩
  · have h1 : Parameter.swapClass X.swap.φ.val = (plane W true).val := X.swap.swapped
    have h2 : Parameter.swapClass (plane W false).val = (plane W true).val := rfl
    rw [← swapClass_swapClass X.swap.φ.val, h1, ← h2, swapClass_swapClass]
  · unfold PacketTable.AubertRow.Star
    rw [hP.sArthur, hP.mkQ, hbeta]
    refine forall_congr' fun j => ?_
    rw [AddChar.map_zero_eq_one]
    constructor <;> intro h <;> linear_combination h

theorem arthurTrace (hB : (L.table none).TrivialEndpoint)
    (hc : L.PointCharacter (oddSO 1) (plane W true)) : L.ArthurTrace := by
  have hS := L.arthurShape hB
  obtain ⟨-, -, -, -, -, hi, hP⟩ := L.arthur_block
  unfold ArthurTrace
  intro x B D
  have h1 : D.PointECR1 x := hc.2.1
  have h2 : D.PointECR2 x := hc.2.2
  have hk : B.C.kind (B.P x).group = .oddSO := by
    rw [B.kind, B.group_eq]
    rfl
  refine ⟨fun f h hm => ?_, fun s f t ht => ?_⟩
  · rw [h1 f h hm, B.pointDistribution_eq _ hP.mkQ, hi, Nat.cast_one, inv_one, one_mul]
  · have hpos : B.PlaneBlock (D.choice x s).pos.factor.param (if s = 0 then 2 else 0) :=
      (hS.2.2.2 s).2.2.1
    have hneg : B.PlaneBlock (D.choice x s).neg.factor.param (if s = 0 then 0 else 2) :=
      (hS.2.2.2 s).2.2.2
    have he := h2 s f (fun hk' => by rw [hk] at hk'; exact nomatch hk') t ht
    unfold PacketTable.pointProduct at he
    rw [B.pointDistribution_eq (P := (D.E x s).split.pos.param) _ hpos.mkQ,
      B.pointDistribution_eq (P := (D.E x s).split.neg.param) _ hneg.mkQ,
      B.pointDistribution_eq (P := B.P x) _ hP.mkQ, hi, Nat.cast_one, inv_one, one_mul] at he
    exact he.symm

/-- The application, from the conversion of the induction inputs and the character
conclusion in the co-tempered range. -/
theorem arthurApplication_of (h : LocalAubertRangeStatement.{u,v,w,i,g,r,o,a,l})
    (hB : ∀ K, (L.table K).TrivialEndpoint) : L.ArthurApplication.{u,v,w,i,g,r,o,a,l} := by
  unfold ArthurApplication
  intro G x B D hδ
  obtain ⟨ranges, app⟩ := h L hB G
  have c : G.CoTempered (plane W true) := arthur_coTempered W
  obtain ⟨closed, hU⟩ := app (plane W true) c hδ
  refine ⟨c, closed, fun U T hin ha hs hv hp hn he => ?_⟩
  have hT : L.PointTemperedInput G := by
    rcases hin with hin | ⟨hpk, hsup⟩ | ⟨C, hbelow, hearly⟩
    · exact hin
    · exact (ranges.2.2.1 hpk).mpr hsup
    · obtain ⟨hpk, hsup⟩ := (ranges.2.2.2 C).2.2 hbelow hearly
      exact (ranges.2.2.1 hpk).mpr hsup
  obtain ⟨-, -, hc⟩ := hU U T hv
  obtain ⟨pre, -, point, free, -⟩ := hc hT ha hs hp hn he
  have hbeta : U.R.beta (B.P x).blocks = -1 := (L.arthurSigns (U.source x le_rfl c) U.J).2.1
  refine ⟨pre, free, point, L.arthurTrace (hB none) point, fun f => ?_⟩
  rw [hn f, hbeta, neg_one_mul]

end LocalSystem

/-- The Arthur plane, given the conversion and character conclusion of the co-tempered
range. -/
theorem localArthurPlane_of (h : LocalAubertRangeStatement.{u,v,w,i,g,r,o,a,l}) :
    LocalArthurPlaneStatement.{u,v,w,i,g,r,o,a,l} := by
  intro p _ F
  exact ⟨arthur_not_tempered _, arthur_coTempered _, fun L hB =>
    ⟨L.arthurShape (hB none), L.arthurSigns, L.arthurTrace (hB none),
      L.arthurApplication_of h hB⟩⟩

theorem localArthurPlane : LocalArthurPlaneStatement.{u,v,w,i,g,r,o,a,l} :=
  localArthurPlane_of localAubertRange

end Langlands.Endoscopy.Classification
