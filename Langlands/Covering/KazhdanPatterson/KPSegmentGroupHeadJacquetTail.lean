import Langlands.Covering.KazhdanPatterson.KPSegmentGroupJacquetTail
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHeadJacquetWords

/-! # Jacquet tails of products of segment heads with a common first member

Let `P = L(Δ₁) × ⋯ × L(Δ_k)` be an irreducible product of heads of segments of one cuspidal rank
`d₀` along an ordering `d`, all of which begin with a member of the same weak class `y`
(`KPMultisegmentOrdering.HasCommonFirstClass`). This module shows that `P` satisfies the tail
condition `KPJacquetTailAvoids` of Kaplan, Lapid and Zou, Lemma 5.8, against every multiset of
weak classes that does not contain `y`
(`KPMultisegmentOrdering.kpJacquetTailAvoids_of_isCosocleProduct`), and that every weak cuspidal
support of `P` is the multiset of the letters of the cuspidal word of `d`. Since the word of the
head `L(Δ)` is read in decreasing order, it ends with the class of the first member of `Δ`, and
the arguments of the module `KPSegmentGroupJacquetTail` apply with first members in place of last
members. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Combinatorics (IsWordInterleaving)

attribute [local instance] trivialCoefficientAction

universe u

/-- If the concatenation of a nonempty family of words has last letter `x` and the last word of
the family is nonempty, then `x` is a letter of the last word. -/
private theorem mem_last_of_getLast?_flatten_ofFn' {α : Type*} {m : ℕ}
    (L : Fin (m + 1) → List α) (hL : L (Fin.last m) ≠ []) {x : α}
    (hx : (List.ofFn L).flatten.getLast? = some x) : x ∈ L (Fin.last m) := by
  rw [List.ofFn_succ_last, List.flatten_concat, List.getLast?_append] at hx
  cases hy : (L (Fin.last m)).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hy) hL
  | some y =>
    rw [hy, Option.some_or, Option.some.injEq] at hx
    subst hx
    exact List.mem_of_getLast? hy

/-- Listing a function along the flattening of a refinement of a two-block shape `(b, t)`: if the
list has last letter `x`, then `x` is the value at a position inside the second block. -/
private theorem exists_second_block_of_getLast?_ofFn' {β : Type*} {r b t : ℕ} (hb : 0 < b)
    (ht : 0 < t) (h : b + t = r) (S : BlockRefinement (BlockShape.ofPair b t hb ht h))
    (G : Fin ((BlockShape.ofPair b t hb ht h).flatten S).length → β) {x : β}
    (hx : (List.ofFn G).getLast? = some x) :
    ∃ j : Fin (S (Fin.last 1)).length,
      G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S ⟨Fin.last 1, j⟩) = x := by
  have hsplit := ofFn_comp_flattenBlockEquiv_symm (BlockShape.ofPair b t hb ht h) S
    (fun q => G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S q))
  simp only [Equiv.apply_symm_apply] at hsplit
  rw [hsplit] at hx
  have hL : (List.ofFn fun j : Fin (S (Fin.last 1)).length =>
      G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S ⟨Fin.last 1, j⟩)) ≠ [] := by
    rw [ne_eq, List.ofFn_eq_nil_iff]
    exact Nat.pos_iff_ne_zero.mp
      (CuspidalSupport.length_pos_of_pos (S (Fin.last 1))
        ((BlockShape.ofPair b t hb ht h).positive (Fin.last 1)))
  exact List.mem_ofFn.mp (mem_last_of_getLast?_flatten_ofFn' (m := 1)
    (fun i => List.ofFn fun j : Fin (S i).length =>
      G ((BlockShape.ofPair b t hb ht h).flattenBlockEquiv S ⟨i, j⟩)) hL hx)

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- All segments of the ordering `d` begin with a member of the weak class `y`: for every segment
`Δ` of `d`, the first member of `Δ` has weak class `y`. This is the weak-class form of the
grouping of the segments of a multisegment by their initial extremity, the counterpart for
products of heads of `KPMultisegmentOrdering.HasCommonLastClass`. -/
def KPMultisegmentOrdering.HasCommonFirstClass {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (y : KPWeakClass hn K H c D ε) : Prop :=
  ∀ i, (d.segments i).memberWeakClass 0 = y

/-- The decreasing word of a cuspidal segment ends with the class of its first member. -/
theorem KPCuspidalSegment.weakWordDown_getLast? (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.weakWordDown.getLast? = some (Δ.memberWeakClass 0) := by
  unfold KPCuspidalSegment.weakWordDown
  rw [List.getLast?_eq_some_getLast (by
      rw [ne_eq, List.ofFn_eq_nil_iff]
      exact Nat.pos_iff_ne_zero.mp Δ.val.length_pos), List.getLast_ofFn]
  congr 2
  simp

/-- The classes of the entries of `d.cuspidalFactorsDown`, as a multiset, are the letters of the
cuspidal word of `d`: reversing each segment permutes the positions of the cuspidal shape. -/
theorem KPMultisegmentOrdering.map_cuspidalFactorsDown_eq_cuspidalWord {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    Multiset.map (fun k => kpWeakClassOf hn K H c D ε (d.cuspidalFactorsDown k)
      (d.cuspidalFamilyDown_isIrreducible k)) Finset.univ.val =
      (d.cuspidalWord : Multiset (KPWeakClass hn K H c D ε)) := by
  classical
  let e := d.shape.flattenBlockEquiv d.cuspidalRefinement
  let g : Fin (d.shape.flatten d.cuspidalRefinement).length → KPWeakClass hn K H c D ε :=
    fun k => (d.segments (e.symm k).1).memberWeakClass (e.symm k).2
  let σ : Fin (d.shape.flatten d.cuspidalRefinement).length ≃
      Fin (d.shape.flatten d.cuspidalRefinement).length :=
    e.symm.trans ((Equiv.sigmaCongrRight fun i => Fin.revPerm).trans e)
  have h1 : d.cuspidalWord = List.ofFn g := by
    unfold KPMultisegmentOrdering.cuspidalWord
    congr 1
  have h2 : (fun k => kpWeakClassOf hn K H c D ε (d.cuspidalFactorsDown k)
      (d.cuspidalFamilyDown_isIrreducible k)) = g ∘ σ := by
    funext k
    have hk : e.symm (σ k) = ⟨(e.symm k).1, Fin.rev (e.symm k).2⟩ := by
      show e.symm (e ((Equiv.sigmaCongrRight fun i => Fin.revPerm) (e.symm k))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    change (d.segments (e.symm k).1).memberWeakClass
        ((d.segments (e.symm k).1).val.length - 1 - (e.symm k).2) =
      (d.segments (e.symm (σ k)).1).memberWeakClass (e.symm (σ k)).2
    rw [hk]
    show (d.segments (e.symm k).1).memberWeakClass
        ((d.segments (e.symm k).1).val.length - 1 - (e.symm k).2) =
      (d.segments (e.symm k).1).memberWeakClass
        ((d.segments (e.symm k).1).val.length - ((e.symm k).2 + 1))
    congr 1
    omega
  rw [h1, ← Fin.univ_val_map, h2]
  change Multiset.map (g ∘ σ)
      (Finset.univ : Finset (Fin (d.shape.flatten d.cuspidalRefinement).length)).val =
    Multiset.map g Finset.univ.val
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

set_option maxHeartbeats 4000000 in
/-- **The last letter of a cuspidal Jacquet word of a product of heads.** Let `P` be the product
of the heads `L(Δᵢ)` along an ordering `d` of rank `N * d₀` whose segments have cuspidal rank
`d₀` and all begin with a member of weak class `y`. If the normalized Jacquet module of `P`
along the uniform shape `(d₀, …, d₀)` has a nonzero morphism to a metaplectic tensor product of
irreducible quasicuspidal `π i`, then the last of the `π i` has weak class `y`. -/
theorem KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq_head
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (y : KPWeakClass hn K H c D ε)
    (hy : d.HasCommonFirstClass y)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (m : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform N d₀ hd))
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (π : ∀ i : Fin (BlockShape.uniform N d₀ hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      (π i).obj.IsIrreducible)
    (hπq : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      IsKPQuasicuspidal (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)) hn (π i).obj.representation)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.uniform N d₀ hd))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform N d₀ hd) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.uniform N d₀ hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform N d₀ hd).size i)) hN π ω' τ)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε (BlockShape.uniform N d₀ hd)).obj
        P).obj ⟶ τ.obj)
    (hf : f ≠ 0) :
    (List.ofFn fun i => kpWeakClassOf hn K H c D ε (π i) (hπ i)).getLast? = some y := by
  have h := d.cuspidalJacquetWord_isWordInterleaving_head hrev hfac hskew hrad hdiag hmap hcochain
    hd hN hrank ω P hP m ω' π hπ hπq τ hτ f hf
  refine h.getLast?_eq ?_ ?_
  · intro u hu
    unfold KPMultisegmentOrdering.headSegmentWords at hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    rw [KPCuspidalSegment.weakWordDown_getLast?, hy i]
  · rw [ne_eq, List.ofFn_eq_nil_iff]
    exact Nat.pos_iff_ne_zero.mp hN

set_option maxHeartbeats 4000000 in
/-- **The last letter on a shape of blocks of size `d₀`, for heads.** Under the hypotheses of
`KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq_head`, let `C` be any block shape of
`N * d₀` all of whose blocks have size `d₀`. If the normalized Jacquet module of `P` along `C`
has a nonzero morphism to a metaplectic tensor product of irreducible quasicuspidal `α k`, then
the last of the `α k` has weak class `y`. -/
theorem KPMultisegmentOrdering.getLast?_eq_of_kpNormalizedJacquet_hom_head
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (y : KPWeakClass hn K H c D ε)
    (hy : d.HasCommonFirstClass y)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (C : BlockShape (N * d₀)) (hC : 0 < C.length) (hCd : ∀ k, C.size k = d₀)
    (m : KPShapeComparison (K := K) (H := H) (c := c) C)
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (α : ∀ k : Fin C.length, KPGenuineSmoothRep.{u, u} (𝒢 (C.size k)) (D (C.size k)).topology ε)
    (hα : ∀ k, letI := (D (C.size k)).topology; (α k).obj.IsIrreducible)
    (hαq : ∀ k, letI := (D (C.size k)).topology
      IsKPQuasicuspidal (𝒢 (C.size k)) (D (C.size k)) hn (α k).obj.representation)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε C)
    (hX : IsGenuineMetaplecticTensorProduct C n (𝒢 (N * d₀)) hn (D (N * d₀)) ε
      (fun k => K (C.size k)) H c m hA (fun k => D (C.size k)) hC α ω' X)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε C).obj P).obj ⟶ X.obj)
    (hf : f ≠ 0) :
    (List.ofFn fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)).getLast? = some y := by
  have hCU := Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hd C hCd
  subst hCU
  exact d.cuspidalJacquetWord_getLast?_eq_head hrev hfac hskew hrad hdiag hmap hcochain hd hN
    hrank y hy ω P hP m ω' α hα hαq X hX f hf

set_option maxHeartbeats 4000000 in
/-- **Weak cuspidal supports of an irreducible product of segment heads.** Let `d` be an
ordering of positive rank `r` whose segments all have cuspidal rank `d₀ > 0`, and let `P` be the
product `L(Δ₁) × ⋯ × L(Δₖ)` along `d` for the central character `ω`. If `P` is irreducible, then
every weak cuspidal support of `P` is the multiset of the weak classes of the entries of
`d.cuspidalFactorsDown`. -/
theorem KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_of_isCosocleProduct
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r d₀ : ℕ} (hr : 0 < r) (hd : 0 < d₀)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (hPirr : letI := (D r).topology; P.obj.IsIrreducible)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε P S) :
    S = Multiset.map (fun k => kpWeakClassOf hn K H c D ε (d.cuspidalFactorsDown k)
      (d.cuspidalFamilyDown_isIrreducible k)) Finset.univ.val := by
  classical
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let I := BlockShape.leviRootSubsetEquiv r (d.shape.flatten d.cuspidalRefinement)
  have hI : kpRootShape r I = d.shape.flatten d.cuspidalRefinement :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hC : 0 < (d.shape.flatten d.cuspidalRefinement).length :=
    CuspidalSupport.length_pos_of_pos _ hr
  obtain ⟨X, hX, g, hg⟩ := d.exists_injective_kpLeviInduction_of_isCosocleProduct hrev hskew hrad
    hdiag hmap hcochain hr I hI hIJ hC ω P hP
  let k := kpWholeLeviEquiv (𝒢 r) (D r)
  let eInd := kpNormalizedInductionShapeIso (𝒢 r) (D r) hn ε I hI X
  let g' := g ≫ eInd.inv
  have hg' : Function.Injective (SmoothRep.hom g') :=
    (SmoothRep.hom_hom_injective eInd.symm).comp hg
  have hsub : P.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε (d.shape.flatten d.cuspidalRefinement)).obj X).obj :=
    ⟨(SmoothRep.pullbackSymmIso k P.obj).inv ≫ (SmoothRep.pullbackFunctor k.symm).map g' ≫
      (SmoothRep.pullbackSymmIso k _).hom,
      (SmoothRep.hom_hom_injective (SmoothRep.pullbackSymmIso k _)).comp
        ((show Function.Injective (SmoothRep.hom ((SmoothRep.pullbackFunctor k.symm).map g'))
          from hg').comp (SmoothRep.hom_hom_injective (SmoothRep.pullbackSymmIso k P.obj).symm))⟩
  have hsizeC : ∀ k, (d.shape.flatten d.cuspidalRefinement).size k = d₀ := by
    intro k
    obtain ⟨q, rfl⟩ := (d.shape.flattenBlockEquiv d.cuspidalRefinement).surjective k
    rw [d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement q]
    exact hrank q.1
  exact IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd _ hC hsizeC P hPirr
    (hmap r hr _) ω d.cuspidalFactorsDown d.cuspidalFamilyDown_isIrreducible X hX
    (kpMetaplecticTensor_quasicuspidal (hτ := hX)
      (hFactors := d.cuspidalFamilyDown_isKPQuasicuspidal)) hsub hS

set_option maxHeartbeats 4000000 in
/-- **Weak cuspidal supports of an irreducible product of segment heads, as a word.** Under the
hypotheses of `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_of_isCosocleProduct`, every weak
cuspidal support of `P` is the multiset of the letters of the cuspidal word of `d`. -/
theorem KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_of_isCosocleProduct
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r d₀ : ℕ} (hr : 0 < r) (hd : 0 < d₀)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (hPirr : letI := (D r).topology; P.obj.IsIrreducible)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε P S) :
    S = (d.cuspidalWord : Multiset (KPWeakClass hn K H c D ε)) :=
  (d.isKPWeakCuspidalSupport_eq_of_isCosocleProduct hrev hfac hskew hrad hdiag hmap hcochain hr hd
    hrank ω P hP hPirr hS).trans d.map_cuspidalFactorsDown_eq_cuspidalWord

set_option maxHeartbeats 8000000 in
/-- **The common first member lies in the support of every Jacquet tail.** Let `P` be the
product `L(Δ₁) × ⋯ × L(Δ_k)` of the heads of the `k` segments of an ordering `d` of rank `N * d₀`
whose segments have cuspidal rank `d₀` and all begin with a member of weak class `y`, and assume
that `P` is irreducible. Let `σ` be an irreducible subquotient of the normalized Jacquet module
of `P` along a composition `(b, t)` that is a metaplectic tensor product `(σ₁ ⊗ σ₂)_ω'` of
irreducible representations. Then `y` belongs to every weak cuspidal support of `σ₂`. -/
theorem KPMultisegmentOrdering.mem_of_isKPWeakCuspidalSupport_of_isSubquotient_head
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (y : KPWeakClass hn K H c D ε)
    (hy : d.HasCommonFirstClass y)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (hPirr : letI := (D (N * d₀)).topology; P.obj.IsIrreducible)
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t) (h : b + t = N * d₀)
    (σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.ofPair b t hb ht h))
    (hσ : letI := (D (N * d₀)).topology
      σ.obj.IsSubquotient
        ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε
          (BlockShape.ofPair b t hb ht h)).obj P).obj)
    (σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε)
    (σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε)
    (hσ₁ : letI := (D b).topology; σ₁.obj.IsIrreducible)
    (hσ₂ : letI := (D t).topology; σ₂.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
        (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c)
      (𝒢 (N * d₀)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (hMTP : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair b t hb ht h).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂) ω' σ)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε σ₂ S) :
    y ∈ S := by
  classical
  let _ : TopologicalSpace (𝒢 (N * d₀)).Extension := (D (N * d₀)).topology
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  -- A cuspidal refinement of `(b, t)` below `σ`.
  obtain ⟨S', X, hX, hXc, ⟨f, hf⟩, ι, hι⟩ :=
    exists_cuspidalRefinement_of_isSubquotient_kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn
      ε (BlockShape.ofPair b t hb ht h) P hPirr σ hMTP.1 hσ
  -- Factor data of `σ` along the refinement.
  have hMTP₂ := (isGenuineMetaplecticTensorProduct_iff_of_comparison
    (BlockShape.ofPair b t hb ht h) n (𝒢 (N * d₀)) hn (D (N * d₀)) ε _ H c m
    (hmap (N * d₀) hr (BlockShape.ofPair b t hb ht h)) hA _ Nat.zero_lt_two _ ω' σ).mp hMTP
  have hπ₂ : ∀ i, letI := (D ((BlockShape.ofPair b t hb ht h).size i)).topology
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
        hb ht h σ₁ σ₂ i).obj.IsIrreducible
    | ⟨0, _⟩ => hσ₁
    | ⟨1, _⟩ => hσ₂
    | ⟨k + 2, hk⟩ => absurd hk (by change ¬ k + 2 < 2; omega)
  have hS'pos : ∀ i, 0 < (S' i).length := fun i =>
    CuspidalSupport.length_pos_of_pos (S' i) ((BlockShape.ofPair b t hb ht h).positive i)
  have hC : 0 < ((BlockShape.ofPair b t hb ht h).flatten S').length :=
    CuspidalSupport.length_pos_of_pos _ hr
  have hdat := exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction
    (BlockShape.ofPair b t hb ht h) S' K hn H c ε D
    (hmap (N * d₀) hr (BlockShape.ofPair b t hb ht h)) Nat.zero_lt_two
    (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
      hb ht h σ₁ σ₂) σ
    (fun i => hmap _ ((BlockShape.ofPair b t hb ht h).positive i) (S' i))
    (hmap (N * d₀) hr ((BlockShape.ofPair b t hb ht h).flatten S')) hS'pos hC
    (hcochain _ hr _) (fun i => hcochain _ _ (S' i)) (hcochain _ hr _) ω' hMTP₂ hπ₂
    (fun i => kpNormalizedJacquet_hasFiniteLength_of_isIrreducible _ (D _) hn ε (S' i) _
      (hπ₂ i))
    (fun i => leviPreimage_isAdmissible_of_isIrreducible _ (D _) hn (S' i))
    X hX (leviPreimage_isAdmissible_of_isIrreducible (𝒢 (N * d₀)) (D (N * d₀)) hn _ X.obj hX)
    hXc ι hι
  obtain ⟨α, hα, ω₀, hXα, hdata⟩ := hdat
  -- `P` embeds in the induction of `X`, so the classes of `α` are those of the members of `d`.
  have hf' : SmoothRep.hom f ≠ 0 := fun h0 => hf (by
    apply SmoothRep.hom_ext'
    rw [h0]
    rfl)
  have hsub := isSubrepresentation_kpNormalizedInduction_of_jacquet_hom (𝒢 (N * d₀))
    (D (N * d₀)) hn ε _ P hPirr X f hf'
  have hwP : IsKPWeakCuspidalSupport hn hA K H c D ε P
      (Multiset.map (fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)) Finset.univ.val) :=
    ⟨_, hC, hmap (N * d₀) hr ((BlockShape.ofPair b t hb ht h).flatten S'), ω₀, α, hα, X, hXα,
      hXc, hsub, rfl⟩
  have hPS := d.isKPWeakCuspidalSupport_eq_of_isCosocleProduct hrev hfac hskew hrad hdiag hmap
    hcochain hr hd hrank ω P hP hPirr hwP
  have hCd : ∀ k, ((BlockShape.ofPair b t hb ht h).flatten S').size k = d₀ := by
    intro k
    have hmem : kpWeakClassOf hn K H c D ε (α k) (hα k) ∈
        Multiset.map (fun q => kpWeakClassOf hn K H c D ε (d.cuspidalFactorsDown q)
          (d.cuspidalFamilyDown_isIrreducible q)) Finset.univ.val := by
      rw [← hPS]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)
    obtain ⟨q, -, hq⟩ := Multiset.mem_map.mp hmem
    have h1 : d.cuspidalShape.size q = ((BlockShape.ofPair b t hb ht h).flatten S').size k :=
      congrArg Sigma.fst hq
    rw [← h1]
    exact hrank (d.cuspidalIndex q).1
  -- The last member of `α` has class `y`, and it lies in the second block.
  have hαq : ∀ k, letI := (D (((BlockShape.ofPair b t hb ht h).flatten S').size k)).topology
      IsKPQuasicuspidal (𝒢 (((BlockShape.ofPair b t hb ht h).flatten S').size k))
        (D (((BlockShape.ofPair b t hb ht h).flatten S').size k)) hn (α k).obj.representation :=
    fun k => isKPQuasicuspidal_factor_of_kpMetaplecticTensor hn _ (𝒢 (N * d₀)) (D (N * d₀)) _ H c
      _ (fun k => D (((BlockShape.ofPair b t hb ht h).flatten S').size k)) ε hA hC α ω₀ X hXα hXc
      k (hα k)
  have hlast := d.getLast?_eq_of_kpNormalizedJacquet_hom_head hrev hfac hskew hrad hdiag hmap
    hcochain hd hN hrank y hy ω P hP _ hC hCd _ ω₀ α hα hαq X hXα f hf
  obtain ⟨j, hj⟩ := exists_second_block_of_getLast?_ofFn' hb ht h S'
    (fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)) hlast
  -- The second block gives a weak cuspidal support of `σ₂` with blocks of size `d₀`.
  obtain ⟨ω₂, Z, hZ, hZc, hZsub⟩ := hdata (Fin.last 1)
  have hsize : ∀ l, (S' (Fin.last 1)).size l = d₀ := fun l =>
    ((BlockShape.ofPair b t hb ht h).flatten_size_flattenBlockEquiv S' ⟨Fin.last 1, l⟩).symm.trans
      (hCd _)
  have hSeq := IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd (S' (Fin.last 1))
    (hS'pos _) hsize _ hσ₂ _ ω₂ _ (isIrreducible_nestedRankRep _ S' K H c ε D α hα _) Z hZ hZc
    hZsub hS
  rw [hSeq]
  refine Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val j, ?_⟩
  rw [← hj]
  exact (kpWeakClassOf_congr ((BlockShape.ofPair b t hb ht h).flatten_size_flattenBlockEquiv S'
    ⟨Fin.last 1, j⟩) (nestedRankRep_heq _ S' K H c ε D α _ j).symm _ _).symm

set_option maxHeartbeats 4000000 in
/-- **The tail condition for a group of segment heads with a common first member.** Let `P` be
the product `L(Δ₁) × ⋯ × L(Δ_k)` of the heads of the `k` segments of an ordering `d` of rank
`N * d₀` whose segments have cuspidal rank `d₀` and all begin with a member of weak class `y`,
and assume that `P` is irreducible. If `y` does not belong to the multiset `T`, then `P`
satisfies the tail condition of Kaplan, Lapid and Zou, Lemma 5.8, against `T`. -/
theorem KPMultisegmentOrdering.kpJacquetTailAvoids_of_isCosocleProduct
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (y : KPWeakClass hn K H c D ε)
    (hy : d.HasCommonFirstClass y)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (hPirr : letI := (D (N * d₀)).topology; P.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn K H c D ε)} (hyT : y ∉ T) :
    KPJacquetTailAvoids hn hA K H c D ε P T := by
  refine ⟨fun S hS hST => ?_,
    fun b t hb ht h σ hσ σ₁ σ₂ hσ₁ hσ₂ m ω' hMTP S hS hST => hyT (Multiset.mem_of_le hST
      (d.mem_of_isKPWeakCuspidalSupport_of_isSubquotient_head hrev hfac hskew hrad hdiag hmap
        hcochain hd hN hrank y hy ω P hP hPirr hb ht h σ hσ σ₁ σ₂ hσ₁ hσ₂ m ω' hMTP hS))⟩
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  have hlen : 0 < d.length := CuspidalSupport.length_pos_of_pos d.shape hr
  have hSeq := d.isKPWeakCuspidalSupport_eq_cuspidalWord_of_isCosocleProduct hrev hfac hskew hrad
    hdiag hmap hcochain hr hd hrank ω P hP hPirr hS
  apply hyT
  apply Multiset.mem_of_le hST
  rw [hSeq, Multiset.mem_coe, d.cuspidalWord_eq_flatten, List.mem_flatten]
  refine ⟨(d.segments ⟨0, hlen⟩).weakWord, List.mem_ofFn.mpr ⟨⟨0, hlen⟩, rfl⟩, ?_⟩
  rw [← hy ⟨0, hlen⟩]
  exact List.mem_ofFn.mpr ⟨⟨0, (d.segments ⟨0, hlen⟩).val.length_pos⟩, rfl⟩

end Family

end Langlands.KazhdanPatterson
