import Langlands.Covering.KazhdanPatterson.KPMultisegmentDistinctSocleHeads
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointPeeling
import Langlands.Covering.KazhdanPatterson.KPMultisegmentGroupedReverseProducts
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitReverseQuotient

/-! # Removing one endpoint from an ordered product of segments -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open CuspidalSupport.LeviAdmissibility (oneBlock)
open GeneralLinear (BlockShape)
open Langlands.Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem exists_get_equiv_of_perm {α : Type*} {l l' : List α} (h : l.Perm l') :
    ∃ e : Fin l'.length ≃ Fin l.length, ∀ i, l.get (e i) = l'.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l l' _ ih =>
      obtain ⟨e, he⟩ := ih
      let p := (finSuccEquiv l'.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv l.length).symm)
      refine ⟨p, ?_⟩
      refine Fin.cases ?_ (fun i => ?_)
      · simp [p]
      · simpa [p] using he i
  | swap a b l =>
      let p := Equiv.swap (0 : Fin (l.length + 2)) 1
      refine ⟨p, ?_⟩
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
      · simp [p]
      · simp [p, show (0 : Fin (l.length + 1)).succ = 1 by rfl]
      · have h₀ : i.succ.succ ≠ (0 : Fin (l.length + 2)) := by
          intro h
          have := congrArg Fin.val h
          simp at this
        have h₁ : i.succ.succ ≠ (1 : Fin (l.length + 2)) := by
          intro h
          have := congrArg Fin.val h
          simp at this
        rw [show p i.succ.succ = i.succ.succ from Equiv.swap_apply_of_ne_of_ne h₀ h₁]
        rfl
  | trans _ _ ih ih' =>
      obtain ⟨e, he⟩ := ih
      obtain ⟨e', he'⟩ := ih'
      exact ⟨e'.trans e, fun i => (he (e' i)).trans (he' i)⟩

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
private abbrev SegmentOrdering := KPMultisegmentOrdering.{u, u} hn hA K H c D ε

local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))
local notation "Ordering" => (SegmentOrdering (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε))
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPGenuineSmoothRep (𝒢 s) (LocalSplitData.topology (D s)) ε
set_option quotPrecheck false in
local notation "CenterChar" s:max => (Subgroup.center (𝒢 s).Extension →* ℂˣ)

namespace KPMultisegmentOrdering

/-- The enumeration consisting of a single segment. -/
def single (Δ : Seg) : Ordering Δ.val.degree where
  length := 1
  segments := fun _ => Δ
  degree_sum := Fin.sum_univ_one _

@[simp]
theorem ofFn_single (Δ : Seg) : List.ofFn (single Δ).segments = [Δ] := by
  change List.ofFn (fun _ : Fin 1 => Δ) = _
  rw [List.ofFn_succ, List.ofFn_zero]

@[simp]
theorem ofFn_ofList (l : List Seg) : List.ofFn (ofList l).segments = l :=
  List.ofFn_get _

/-- Equality up to permutation of the two enumerating lists yields a permutation of their
positions. -/
theorem exists_permute_eq_of_list_perm {r : ℕ} {d d' : Ordering r}
    (h : (List.ofFn d.segments).Perm (List.ofFn d'.segments)) :
    ∃ p : Equiv.Perm (Fin d.length), d.permute p = d' := by
  have hl : d.length = (List.ofFn d.segments).length := List.length_ofFn.symm
  have hl' : d'.length = (List.ofFn d'.segments).length := List.length_ofFn.symm
  obtain ⟨e, he⟩ := exists_get_equiv_of_perm h
  let e' := (finCongr hl').trans (e.trans (finCongr hl).symm)
  have he' (i : Fin d'.length) : d.segments (e' i) = d'.segments i := by
    have hi := he (finCongr hl' i)
    rw [List.get_ofFn, List.get_ofFn] at hi
    exact hi
  let p := (finCongr ((hl.trans h.length_eq).trans hl'.symm)).trans e'
  refine ⟨p, ext_of_ofFn_eq ?_⟩
  apply List.ext_get
  · simpa [permute] using (hl.trans h.length_eq).trans hl'.symm
  · intro j hj hj'
    simpa [p, permute, List.get_ofFn, finCongr] using he' ⟨j, by simpa using hj'⟩

/-- Moving a segment to the front of the enumeration separates its degree from that of the
remaining list. -/
theorem degree_add_of_list_perm_cons {b r : ℕ} {d : Ordering r} {l : Ordering b}
    {Δ : Seg} (h : (List.ofFn d.segments).Perm (Δ :: List.ofFn l.segments)) :
    Δ.val.degree + b = r := by
  have hm : d.multisegment = Δ ::ₘ l.multisegment := Multiset.coe_eq_coe.mpr h
  rw [← d.multisegment_degree, hm, KPMultisegment.degree, Multiset.map_cons, Multiset.sum_cons]
  rw [← KPMultisegment.degree, l.multisegment_degree]

variable [NeZero n] {R : KPSegmentRepresentationChoice hn hA K H c D ε}

/-- Permuting a pairwise weakly unlinked list preserves its product at the given character. -/
theorem IsPairwiseWeaklyUnlinked.isProductOf_of_list_perm
    {r : ℕ} {d d' : Ordering r} (hUn : d.IsPairwiseWeaklyUnlinked)
    {ω : CenterChar r} {P : 𝓡 r} (hP : d.IsProductOf R ω P)
    (h : (List.ofFn d.segments).Perm (List.ofFn d'.segments))
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε) (hr : 0 < r) :
    d'.IsProductOf R ω P := by
  obtain ⟨p, rfl⟩ := exists_permute_eq_of_list_perm h
  exact hUn.isProductOf_permute hP p hR hpair hcalc hcomm hlink hr

private theorem isProductOf_of_one_block
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) (g : Ordering r)
    (hShape : oneBlock r hr = g.shape) (hg : 0 < g.length)
    {ω : CenterChar r} {X : 𝓡 r} (hi : letI := (D r).topology; X.obj.IsIrreducible)
    (hω : letI := (D r).topology
      HasScalarCharacter X.obj.representation (Subgroup.center (𝒢 r).Extension).subtype ω)
    (π : ∀ i : Fin g.length, 𝓡 (g.shape.size i))
    (hπ : ∀ i, R (g.segments i) (π i)) (hXπ : ∀ i, HEq X (π i)) :
    g.IsProductOf R ω X := by
  let B := oneBlock r hr
  obtain ⟨m, hm⟩ := hcalc.mapData r hr B
  obtain ⟨τ, hτ⟩ := exists_kpTensor_of_centralCharacter_values B Nat.one_pos hr m hm
    hcalc.skew hcalc.radical hcalc.torus (fun _ => X) (fun _ => hi) m ω
    ⟨genuine_of_hasScalarCharacter X hi ω hω, fun a =>
      (kpScalarPowerValue_eq_character X hi ω hω hA a).symm.trans
        (Fin.prod_univ_one (fun _ => kpScalarPowerValue X a)).symm⟩
  obtain ⟨e⟩ := hcalc.oneBlockProduct r hr X hi ω hω m τ hτ
  obtain ⟨m', -⟩ := hcalc.mapData r hr g.shape
  obtain ⟨τ', hτ', ⟨e'⟩⟩ := exists_kpTensor_of_shape_eq hShape Nat.one_pos hg
    (fun _ => X) π (fun _ i' _ => hXπ i') m m' ω τ hτ
  exact Or.inl ⟨hg, π, hπ, m', τ', hτ', ⟨e.symm ≪≫ e'⟩⟩

/-- The chosen representation of a segment realizes the ordered product along its
one-segment enumeration at its central character. -/
theorem single_isProductOf (hR : R.IsCoherent)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : Seg) {ω : CenterChar Δ.val.degree} {X : 𝓡 Δ.val.degree} (hX : R Δ X)
    (hω : letI := (D Δ.val.degree).topology
      HasScalarCharacter X.obj.representation (Subgroup.center (𝒢 Δ.val.degree).Extension).subtype ω) :
    (single Δ).IsProductOf R ω X := by
  let g := single Δ
  let π (i : Fin g.length) : 𝓡 (g.shape.size i) := X
  have hπ (i : Fin g.length) : R (g.segments i) (π i) := hX
  exact isProductOf_of_one_block hcalc Δ.val.degree_pos g rfl Nat.one_pos
    (hR.isIrreducible Δ X hX) hω π hπ (fun _ => HEq.rfl)

/-- A product of unlinked segments can be regrouped in both coarse orders at its character
after a permutation into two parts with irreducible products. -/
theorem IsPairwiseWeaklyUnlinked.isKPInducedProduct_pair_of_list_perm
    {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = r)
    {d : Ordering r} {d₁ : Ordering a} {d₂ : Ordering b}
    (hUn : d.IsPairwiseWeaklyUnlinked)
    (hPerm : (List.ofFn d.segments).Perm (List.ofFn d₁.segments ++ List.ofFn d₂.segments))
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {ω₁ : CenterChar a} {ω₂ : CenterChar b} {X : 𝓡 a} {Y : 𝓡 b}
    (hPX : d₁.IsProductOf R ω₁ X) (hPY : d₂.IsProductOf R ω₂ Y)
    (hX : letI := (D a).topology; X.obj.IsIrreducible)
    (hY : letI := (D b).topology; Y.obj.IsIrreducible)
    {ω : CenterChar r} {P : 𝓡 r} (hP : d.IsProductOf R ω P) :
    let h' := (Nat.add_comm b a).trans h
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y) ω P ∧
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha h' Y X) ω P := by
  have hPerm' : (List.ofFn d.segments).Perm (List.ofFn (append ha hb h d₁ d₂).segments) := by
    rwa [ofFn_append]
  obtain ⟨p, hp⟩ := exists_permute_eq_of_list_perm hPerm'
  have hUn' : (append ha hb h d₁ d₂).IsPairwiseWeaklyUnlinked := hp ▸ hUn.permute p
  have hP' : (append ha hb h d₁ d₂).IsProductOf R ω P :=
    hUn.isProductOf_of_list_perm hP hPerm' hR hpair hcalc hcomm hlink (by omega)
  let C := BlockShape.ofPair a b ha hb h
  let dC := blockPairFamily (T := fun s => Ordering s) ha hb h d₁ d₂
  let π := blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y
  let ωπ := blockPairFamily (T := fun s => CenterChar s) ha hb h ω₁ ω₂
  have hπProd (i : Fin C.length) : (dC i).IsProductOf R (ωπ i) (π i) := by
    change Fin 2 at i
    fin_cases i
    · exact hPX
    · exact hPY
  obtain ⟨hInd, hRev⟩ := hUn'.isKPInducedProduct_of_flatten (by omega) C hR hpair hcalc hcomm
    hlink (blockPairFamily_isIrreducible ha hb h X Y hX hY) hπProd hP'
  have h' : b + a = r := (Nat.add_comm b a).trans h
  exact ⟨hInd, hRev.of_shape_eq (BlockShape.ofPair_reverse a b ha hb h h') Nat.zero_lt_two
    (blockPairFamily_rev_heq (T := fun s => 𝓡 s) ha hb h h' X Y).symm⟩

end KPMultisegmentOrdering

namespace KPSegmentEndpoint

/-- For a choice of segment representations, a segment with more than one member embeds
into the product of the chosen endpoint singleton and the chosen truncation, and is a
quotient of the reverse product, at a central character of the chosen segment representation. -/
def HasSplitMaps (e : KPSegmentEndpoint)
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) : Prop :=
  ∀ (Δ : Seg) (hLong : 1 < Δ.val.length)
    {S : 𝓡 Δ.val.degree} {A : 𝓡 (e.singleton Δ).val.degree}
    {B : 𝓡 (e.truncate Δ hLong).val.degree},
    R Δ S → R (e.singleton Δ) A → R (e.truncate Δ hLong) B →
      ∃ ω : CenterChar Δ.val.degree,
        (letI := (D Δ.val.degree).topology
         HasScalarCharacter S.obj.representation
           (Subgroup.center (𝒢 Δ.val.degree).Extension).subtype ω) ∧
        IsKPSubrepresentationAndReverseQuotient hn hA
          (e.singleton Δ).val.degree_pos (e.truncate Δ hLong).val.degree_pos
          (e.singleton_degree_add_truncate_degree Δ hLong) A B S ω

variable [NeZero n]

/-- Segment socles have split maps at the first endpoint. -/
theorem hasSplitMaps_first (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε) :
    KPSegmentEndpoint.first.HasSplitMaps
      (KPCuspidalSegment.IsSocleRepresentation
        (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)) := by
  intro Δ hLong S A B hS hA' hB
  obtain ⟨ω, hS⟩ := hS
  obtain ⟨ωA, hA'⟩ := hA'
  obtain ⟨ωB, hB⟩ := hB
  exact ⟨ω, IsKPSegmentSocle.hasCentralCharacter hn hA K H c D ε hS,
    hcalc.segmentSocle_split_subrepresentation_and_reverseQuotient hrev
      Δ 1 Nat.one_pos hLong hS hA' hB⟩

/-- Segment cosocles have split maps at the last endpoint. -/
theorem hasSplitMaps_last (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPSegmentHeadReversedSocleFor hn hA K H c D ε) :
    KPSegmentEndpoint.last.HasSplitMaps
      (KPCuspidalSegment.IsHeadRepresentation
        (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)) := by
  intro Δ hLong S A B hS hA' hB
  obtain ⟨ω, hS⟩ := hS
  obtain ⟨ωA, hA'⟩ := hA'
  obtain ⟨ωB, hB⟩ := hB
  let ΔI := KPSegmentEndpoint.last.truncate Δ hLong
  let ΔT := KPSegmentEndpoint.last.singleton Δ
  have hSr := hrev Δ ω S hS
  have hIr := hrev ΔI ωB B hB
  have hTr := hrev ΔT ωA A hA'
  refine ⟨ω, IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hS, ?_⟩
  exact hcalc.segmentHead_split_subrepresentation_and_reverseQuotient Δ.val
    Δ.property.1.1 Δ.property.1.2 (Δ.val.length - 1) (Nat.sub_pos_of_lt hLong)
    (Nat.sub_lt Δ.val.length_pos Nat.one_pos) hS hB hA' hSr hIr hTr

end KPSegmentEndpoint

end Langlands.KazhdanPatterson
