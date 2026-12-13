import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingRigidity
import Langlands.AllFieldBZ.Representation.Classification.MultisegmentSocleExhaustionProof
import Langlands.AllFieldBZ.Representation.Classification.AdjacentUnlinkedSegmentSocleSwap
import Langlands.AllFieldBZ.Representation.Classification.SegmentOrderSupport
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductComparison
import Langlands.Combinatorics.FinitePermutationSortingProof
import Langlands.Combinatorics.FiniteOccurrenceMatching

/-! At fixed cuspidal content the ordinary socle parameters form a finite upper bound. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open Langlands.GeneralLinear _root_.CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.Classification (IsIrreducibleSubrepresentation)
open Langlands.AllFieldBZ.Classification.SegmentProductCuspidalEmbedding (embedsCuspidal_induced)

universe uF uV

private theorem ofFn_eq_of_orderIso {α : Type*} {r s : ℕ}
    (f : Fin r → α) (g : Fin s → α) (a : Fin r ≃o Fin s)
    (h : ∀ i, f i = g (a i)) : List.ofFn f = List.ofFn g := by
  have hrs : r = s := by simpa using Fintype.card_congr a.toEquiv
  subst s
  have ha : a = OrderIso.refl (Fin r) := Subsingleton.elim _ _
  have hf : f = g := funext fun i => by
    simpa only [ha, OrderIso.refl_apply] using h i
  rw [hf]

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData} {n : ℕ}

private theorem ordered_iso {d d' : T.SegmentProductDatum.{uV,uF} n}
    (ho : d.IsPrecedenceOrdered) (ho' : d'.IsPrecedenceOrdered)
    (hd : d.HasSegmentSocles) (hd' : d'.HasSegmentSocles)
    (hm : d.multisegment = d'.multisegment) :
    letI := T.topology; Nonempty (d.induced ≅ d'.induced) := by
  classical
  let := T.topology
  obtain ⟨e, he⟩ := Langlands.Combinatorics.exists_equiv_of_ofFn_multiset_eq d.segments d'.segments hm
  let x (i : Fin d.length) : ℝ := -((e i).val : ℝ)
  let P (σ : Equiv.Perm (Fin d.length)) : Prop :=
    (d.permute σ).IsPrecedenceOrdered ∧ Nonempty (d.induced ≅ (d.permute σ).induced)
  have hP0 : P (Equiv.refl _) := ⟨ho, ⟨Iso.refl _⟩⟩
  have hPstep : ∀ σ, P σ → ∀ j (h : j + 1 < d.length),
      x (σ ⟨j, by omega⟩) < x (σ ⟨j + 1, h⟩) →
      P ((Equiv.swap ⟨j, by omega⟩ ⟨j + 1, h⟩).trans σ) := by
    intro σ hP j h hlt
    let D := d.permute σ
    have hinv : e (σ ⟨j + 1, h⟩) < e (σ ⟨j, by omega⟩) := by
      dsimp only [x] at hlt
      exact_mod_cast (neg_lt_neg_iff.mp hlt)
    have hu : ¬ (D.segments ⟨j, by change j < d.length; omega⟩).IsLinked
        (D.segments ⟨j + 1, h⟩) := by
      intro hlink
      rcases hlink.precedes_or_precedes with hp | hp
      · exact hP.1 ⟨j, by change j < d.length; omega⟩ ⟨j + 1, h⟩ (by
          change j < j + 1
          omega) hp
      · apply ho' _ _ hinv
        change (d.segments (σ ⟨j + 1, h⟩)).Precedes
          (d.segments (σ ⟨j, by omega⟩)) at hp
        rwa [he, he] at hp
    have horder := hP.1.permute_adjacentSwap j h hu
    obtain ⟨e₁⟩ := hP.2
    obtain ⟨e₂⟩ := adjacentUnlinkedSegmentSocleSwap T
      (unlinkedSegmentSocleProductIrreducible F T) D (hd.permute σ) j h hu
    exact ⟨horder, ⟨e₁ ≪≫ e₂⟩⟩
  obtain ⟨σ, hP, hanti⟩ := Combinatorics.finitePermutationSorting d.length x P hP0 hPstep
  have hmono : Monotone (σ.trans e) := by
    intro i j hij
    have h := hanti hij
    change -((e (σ j)).val : ℝ) ≤ -((e (σ i)).val : ℝ) at h
    exact_mod_cast (neg_le_neg_iff.mp h)
  have hstrict : StrictMono (σ.trans e) :=
    hmono.strictMono_of_injective (σ.trans e).injective
  let a : Fin d.length ≃o Fin d'.length :=
    { toEquiv := σ.trans e
      map_rel_iff' := hstrict.le_iff_le }
  have hlist : List.ofFn (d.permute σ).segments = List.ofFn d'.segments :=
    ofFn_eq_of_orderIso _ _ a (fun i => by
      change d.segments (σ i) = d'.segments (e (σ i))
      exact he (σ i))
  obtain ⟨E⟩ := SegmentProductDatum.nonempty_iso_of_ofFn_segments_eq hlist (hd.permute σ) hd'
  obtain ⟨E₀⟩ := hP.2
  exact ⟨E₀ ≪≫ E⟩

/-- Ordinary socle parameters determine the isomorphism class. -/
theorem socle_iso {d e : T.SegmentProductDatum.{uV,uF} n}
    {π σ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hπ : d.IsZelevinskySocle π) (hσ : e.IsZelevinskySocle σ)
    (hm : d.multisegment = e.multisegment) : letI := T.topology; Nonempty (π ≅ σ) := by
  let := T.topology
  obtain ⟨E⟩ := ordered_iso hπ.1 hσ.1 hπ.2.1 hσ.2.1 hm
  let f := SmoothRep.equivOfIso E
  obtain ⟨hi,j,hj,_⟩ := hπ.2.2
  obtain ⟨g⟩ := hσ.2.2.nonempty_equiv_of_subrepresentation hi
    (f.toIntertwiningMap.comp j) (f.injective.comp hj)
  exact ⟨SmoothRep.mkIso g⟩

/-- The parameter set over a fixed multiset of cuspidal data. -/
abbrev Fiber (s : Multiset (CuspidalDatum.{uV,uF} T)) :=
  {a : Multisegment.{uV,uF} T // a.cuspidalContent = s}

private theorem card_le (a : Multisegment.{uV,uF} T) : a.card ≤ a.cuspidalContent.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih =>
    rw [Multiset.card_cons, Multisegment.cuspidalContent_cons, Multiset.card_add,
      Segment.card_cuspidalContent]
    have := Δ.length_pos
    omega

private theorem entry_bound {s : Multiset (CuspidalDatum.{uV,uF} T)}
    (a : Fiber s) (Δ : Segment.{uV,uF} T) (h : Δ ∈ a.val) : Δ.base ∈ s ∧ Δ.length ≤ s.card := by
  obtain ⟨b,hb⟩ := Multiset.exists_cons_of_mem h
  rw [← a.property, hb, Multisegment.cuspidalContent_cons, Multiset.card_add, Segment.card_cuspidalContent]
  exact ⟨Multiset.mem_add.mpr (.inl ((Δ.mem_cuspidalContent _).mpr Δ.base_mem_support)),
    Nat.le_add_right ..⟩

theorem finite_fiber (s : Multiset (CuspidalDatum.{uV,uF} T)) : Finite (Fiber s) := by
  classical
  let I := {Δ : Segment.{uV,uF} T // Δ.base ∈ s ∧ Δ.length ≤ s.card}
  let enc : I → ↥s.toFinset × Fin (s.card+1) := fun Δ =>
    (⟨Δ.val.base,Multiset.mem_toFinset.mpr Δ.property.1⟩,⟨Δ.val.length,Nat.lt_succ_iff.mpr Δ.property.2⟩)
  have : Finite I := by
    apply Finite.of_injective enc
    rintro ⟨⟨ρ,l,hl⟩,h⟩ ⟨⟨ρ',l',hl'⟩,h'⟩ he
    have hb : ρ = ρ' := congrArg (fun p => p.1.val) he
    have hlen : l = l' := congrArg (fun p => p.2.val) he
    subst ρ' l'
    rfl
  let count : Fiber s → I → Fin (s.card+1) := fun a Δ =>
    ⟨a.val.count Δ.val, Nat.lt_succ_iff.mpr ((Multiset.count_le_card ..).trans
      ((card_le a.val).trans_eq (congrArg Multiset.card a.property)))⟩
  apply Finite.of_injective count
  intro a b hab
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro Δ
  by_cases h : Δ.base ∈ s ∧ Δ.length ≤ s.card
  · exact congrArg Fin.val (congrFun hab ⟨Δ,h⟩)
  · rw [Multiset.count_eq_zero_of_notMem (mt (entry_bound a Δ) h),
      Multiset.count_eq_zero_of_notMem (mt (entry_bound b Δ) h)]

/-- Choose the actual segment heads in decreasing order of their means. -/
theorem order_heads (a : Multisegment.{uV,uF} T) (h : a.degree = n) :
    ∃ d : T.SegmentProductDatum.{uV,uF} n, d.multisegment = a ∧ Heads d ∧ Ordered d := by
  let := T.topology
  let l := a.toList
  let f := l.get
  have ha : (List.ofFn f : Multiset _) = a := by simp only [f,l,List.ofFn_get, Multiset.coe_toList]
  obtain ⟨σ,_,hs⟩ := Combinatorics.finitePermutationSorting l.length (fun j => mean (f j))
    (fun _ => True) trivial (by intros; trivial)
  let g := fun j => f (σ j)
  have hg : (List.ofFn g : Multiset _) = a := by
    rw [← ha, ← Fin.univ_val_map, ← Fin.univ_val_map]
    exact (Multiset.map_map _ _ _).symm.trans (congrArg (Multiset.map f)
      (Multiset.map_univ_val_equiv σ))
  have hsum : ∑ i, (g i).degree = n := by
    rw [← hg, Multisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
      List.sum_ofFn] at h
    exact h
  choose B hB using fun j => segmentHeadExistence T (g j)
  exact ⟨⟨l.length,g,hsum,B⟩,hg,hB,hs⟩

theorem heads_nontrivial (hn : 0 < n) (d : T.SegmentProductDatum.{uV,uF} n) (hd : Heads d) :
    letI := T.topology; Nontrivial d.induced := by
  let := T.topology
  rcases Nat.eq_zero_or_pos d.length with hlen | hlen
  · have hsum := d.degree_sum
    have : IsEmpty (Fin d.length) := hlen ▸ Fin.isEmpty'
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact (hn.ne hsum).elim
  · apply Derivative.ProductVanishing.nontrivial_normalizedProduct T d.shape d.blocks _ ⟨0, hlen⟩
    intro i
    obtain ⟨_, _, hi⟩ := hd i
    let := hi.1
    exact Langlands.CuspidalSupport.nontrivial_of_isIrreducible (d.blocks i).representation

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
