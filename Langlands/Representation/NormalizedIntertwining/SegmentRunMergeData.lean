import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapPerm

/-!
# The source datum of an arrangement

Before the reversal of its items, an arrangement lists the members of every item in the order
of the segment: position `r` of the item `(i, lo, hi)` holds the member `lo + r`. The flattened
source datum is the segment datum permuted by `srcPerm`; the block-diagonal reversal of the
items is `arrPerm * srcPerm⁻¹` in segment positions. Two arrangements with the same list of
members in source order (such as an item `(i, lo, lo)` followed by `(i, lo + 1, hi)`, and the
merged item `(i, lo, hi)`) have the same `srcPerm`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

section Lists

/-- Listing a function on `Fin (∑ i, L i)` in order is listing it block after block. -/
theorem ofFn_finSigmaFinEquiv_symm {α : Type*} {r : ℕ} {L : Fin r → ℕ}
    (g : (Σ i : Fin r, Fin (L i)) → α) :
    (List.ofFn fun k => g (finSigmaFinEquiv.symm k)) =
      (List.ofFn fun i => List.ofFn fun j => g ⟨i, j⟩).flatten := by
  classical
  let e : (Σ i : Fin r, Fin (L i)) ≃ Fin (∑ i, L i) := finSigmaFinEquiv
  let R : (Σ i : Fin r, Fin (L i)) → (Σ i : Fin r, Fin (L i)) → Prop := fun a b => e a < e b
  have hkey : (List.ofFn fun k => e.symm k) =
      (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i : Fin r, Fin (L i))).flatten := by
    have h1 : (List.ofFn fun k => e.symm k).Pairwise R := by
      rw [List.pairwise_ofFn]
      intro i j hij
      change e (e.symm i) < e (e.symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hij
    have h2 : (List.ofFn fun i => List.ofFn fun j =>
        (⟨i, j⟩ : Σ i : Fin r, Fin (L i))).flatten.Pairwise R := by
      rw [List.pairwise_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        rw [List.pairwise_ofFn]
        intro j j' hjj'
        exact (GeneralLinear.BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hjj'⟩)
      · rw [List.pairwise_ofFn]
        intro i i' hii' x hx y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hy
        exact (GeneralLinear.BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr (Or.inl hii')
    have hn1 : (List.ofFn fun k => e.symm k).Nodup := by
      change List.Pairwise (· ≠ ·) _
      refine h1.imp ?_
      intro a b h hab
      subst hab
      exact lt_irrefl _ h
    have hn2 : (List.ofFn fun i => List.ofFn fun j =>
        (⟨i, j⟩ : Σ i : Fin r, Fin (L i))).flatten.Nodup := by
      change List.Pairwise (· ≠ ·) _
      refine h2.imp ?_
      intro a b h hab
      subst hab
      exact lt_irrefl _ h
    refine List.Perm.eq_of_pairwise (le := R)
      (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) h1 h2 ?_
    refine (List.perm_ext_iff_of_nodup hn1 hn2).2 fun x => ?_
    constructor
    · intro _
      rw [List.mem_flatten]
      exact ⟨_, List.mem_ofFn.mpr ⟨x.1, rfl⟩, List.mem_ofFn.mpr ⟨x.2, rfl⟩⟩
    · intro _
      exact List.mem_ofFn.mpr ⟨e x, e.symm_apply_apply x⟩
  have h := congrArg (List.map g) hkey
  rw [List.map_ofFn, List.map_flatten, List.map_ofFn] at h
  simpa only [Function.comp_def, List.map_ofFn] using h

/-- Listing a function on the positions of a flattened shape in their order is listing it
block after block. -/
theorem ofFn_flattenBlockEquiv_symm {α : Type*} {r : ℕ} (B : BlockShape r)
    (S : BlockRefinement B) (g : (Σ i : Fin B.length, Fin (S i).length) → α) :
    (List.ofFn fun k => g ((B.flattenBlockEquiv S).symm k)) =
      (List.ofFn fun i => List.ofFn fun j => g ⟨i, j⟩).flatten :=
  ofFn_finSigmaFinEquiv_symm g

/-- Functions with equal lists of values agree after the cast of their domains. -/
theorem ofFn_apply_eq_of_ofFn_eq {α : Type*} {a b : ℕ} {f : Fin a → α} {f' : Fin b → α}
    (h : List.ofFn f = List.ofFn f') (hab : a = b) (i : Fin a) : f i = f' (Fin.cast hab i) := by
  subst hab
  have h' := List.ofFn_injective h
  subst h'
  rfl

end Lists

section Source

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ} {A : List (Fin m × ℕ × ℕ)}
  (hA : IsArrangement k A)

/-- The members of an item in the order of the segment. -/
def itemSrcList (x : Fin m × ℕ × ℕ) : List (Fin m × ℕ) :=
  (List.range' x.2.1 (itemLen x)).map fun j => (x.1, j)

/-- The positions of the flattened source arrangement as segment positions: the reversal of
every item followed by the positions of the arrangement. -/
def srcPosition :
    Fin ((arrShape n hA).flatten (arrRefinement n hA)).length ≃ (Σ i, Fin (k i + 1)) :=
  (blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)).trans
    (arrPosition n hA)

theorem srcPosition_eq_arrPosition (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) :
    srcPosition n hA q = arrPosition n hA
      (blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm) q) :=
  rfl

/-- The member at position `r` of item `g` of the source arrangement is `lo + r`. -/
theorem srcPosition_flattenBlockEquiv (g : Fin A.length) (r : Fin (itemLen A[g])) :
    (srcPosition n hA ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩)).1 =
        (A[g]).1 ∧
      ((srcPosition n hA ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩)).2 : ℕ) =
        (A[g]).2.1 + r := by
  have hbd : blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
      ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩) =
      (arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, Fin.revPerm r⟩ := by
    unfold blockDiagonalPermutation
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [srcPosition_eq_arrPosition, hbd, arrPosition_flattenBlockEquiv]
  refine ⟨rfl, (memberEquiv_snd hA _).trans ?_⟩
  have hv := hA.valid g
  have hr : (r : ℕ) < itemLen A[g] := r.isLt
  have hrev : ((Fin.revPerm r : Fin (itemLen A[g])) : ℕ) = itemLen A[g] - 1 - r := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  change (A[g]).2.2 - ((Fin.revPerm r : Fin (itemLen A[g])) : ℕ) = _
  rw [hrev]
  unfold itemLen at hr ⊢
  omega

/-- The list of the members of the flattened source arrangement is the concatenation of the
member lists of the items. -/
theorem ofFn_srcPosition :
    (List.ofFn fun q => ((srcPosition n hA q).1, ((srcPosition n hA q).2 : ℕ))) =
      (A.map itemSrcList).flatten := by
  let F : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length → Fin m × ℕ :=
    fun q => ((srcPosition n hA q).1, ((srcPosition n hA q).2 : ℕ))
  have h := ofFn_flattenBlockEquiv_symm (arrShape n hA) (arrRefinement n hA)
    (fun q => F ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) q))
  have hF : (fun k => F ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)
      (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm k))) = F :=
    funext fun k => congrArg F (Equiv.apply_symm_apply _ k)
  rw [hF] at h
  change List.ofFn F = _
  rw [h]
  congr 1
  refine List.ext_getElem (by simp) fun g h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  refine List.ext_getElem ?_ fun r hr₁ hr₂ => ?_
  · rw [List.length_ofFn, itemSrcList, List.length_map, List.length_range']
    rfl
  rw [List.getElem_ofFn]
  have hs := srcPosition_flattenBlockEquiv n hA ⟨g, by simpa using h₁⟩ ⟨r, by simpa using hr₁⟩
  simp only [itemSrcList, List.getElem_map, List.getElem_range']
  exact Prod.ext (hs.1.trans (by simp)) (hs.2.trans (by simp))

/-- The permutation of the segment positions that puts at every position of the flattened
source arrangement its member there. -/
def srcPerm : Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  ((finCongr (flatten_arrShape_length n hA)).symm.trans
    ((srcPosition n hA).trans (segmentPosition k))).symm

theorem srcPerm_spec (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) :
    (segmentPosition k).symm ((srcPerm n hA)⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
      srcPosition n hA q := by
  change (segmentPosition k).symm ((segmentPosition k) (srcPosition n hA
    ((finCongr (flatten_arrShape_length n hA)).symm
      (Fin.cast (flatten_arrShape_length n hA) q)))) = _
  rw [Equiv.symm_apply_apply]
  congr 1

/-- The block-diagonal reversal of the items, in segment positions. -/
theorem blockDiagonalPermutation_arr_heq :
    HEq (blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (arrPerm n hA * (srcPerm n hA)⁻¹) := by
  refine perm_heq_of_length (flatten_arrShape_length n hA) _ _ fun q => ?_
  have h1 : (srcPerm n hA)⁻¹ (Fin.cast (flatten_arrShape_length n hA) q) =
      segmentPosition k (srcPosition n hA q) := by
    rw [← srcPerm_spec n hA q, Equiv.apply_symm_apply]
  rw [Equiv.Perm.mul_apply, h1, srcPosition_eq_arrPosition, arrPerm_apply_arrPosition]
  rfl

variable {A' : List (Fin m × ℕ × ℕ)} (hA' : IsArrangement k A')

/-- Arrangements with the same members in source order have the same source permutation. -/
theorem srcPerm_eq (hsrc : (A.map itemSrcList).flatten = (A'.map itemSrcList).flatten) :
    srcPerm n hA = srcPerm n hA' := by
  have hl := (flatten_arrShape_length n hA).trans (flatten_arrShape_length n hA').symm
  have hof := (ofFn_srcPosition n hA).trans (hsrc.trans (ofFn_srcPosition n hA').symm)
  rw [← inv_inj]
  ext j
  change (segmentPosition k (srcPosition n hA
      ((finCongr (flatten_arrShape_length n hA)).symm j)) : ℕ) =
    (segmentPosition k (srcPosition n hA'
      ((finCongr (flatten_arrShape_length n hA')).symm j)) : ℕ)
  have hq : (finCongr (flatten_arrShape_length n hA')).symm j =
      Fin.cast hl ((finCongr (flatten_arrShape_length n hA)).symm j) := Fin.ext rfl
  rw [hq]
  generalize (finCongr (flatten_arrShape_length n hA)).symm j = q
  have h := ofFn_apply_eq_of_ofFn_eq hof hl q
  have h1 : (srcPosition n hA q).1 = (srcPosition n hA' (Fin.cast hl q)).1 :=
    congrArg Prod.fst h
  have h2 : ((srcPosition n hA q).2 : ℕ) = (srcPosition n hA' (Fin.cast hl q)).2 :=
    congrArg Prod.snd h
  have hs : srcPosition n hA q = srcPosition n hA' (Fin.cast hl q) :=
    Sigma.ext h1 ((Fin.heq_ext_iff (by rw [h1])).mpr h2)
  rw [hs]

end Source

section SourceData

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ} {A : List (Fin m × ℕ × ℕ)}
  (hA : IsArrangement k A)

theorem srcPosition_fst (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) :
    (srcPosition n hA q).1 =
      (A[(((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm q).1]).1 := by
  obtain ⟨⟨g, r⟩, rfl⟩ := ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).surjective q
  rw [(srcPosition_flattenBlockEquiv n hA g r).1]
  simp only [Equiv.symm_apply_apply]

variable (z : Equiv.Perm (Fin (∑ i, (k i + 1))))
  (hz : ∀ q, (segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
    srcPosition n hA q)

include hz in
/-- The flattened source shape of an arrangement is the permuted segment shape. -/
theorem srcShape_eq :
    (arrShape n hA).flatten (arrRefinement n hA) = permutedShape (segmentShape n k) z := by
  refine BlockShape.ext_of_size (flatten_arrShape_length n hA) fun q => ?_
  change _ = n ((segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q))).1 + 1
  rw [hz, srcPosition_fst]
  rfl

include hz in
/-- The flattened source blocks of an arrangement are the permuted segment blocks. -/
theorem srcBlocks_heq {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
    (π : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) :
    HEq (Parabolic.flattenedSmoothFamily F T (arrShape n hA) (arrRefinement n hA)
        (arrBlocks T n k π hA))
      (permutedBlocks z (segmentBlocks T k π)) := by
  refine blocks_heq_of_shape_heq T rfl (heq_of_eq (srcShape_eq n hA z hz))
    (flatten_arrShape_length n hA) _ _ fun q => ?_
  change HEq (π (A[((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm q |>.1]).1)
    (π ((segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q))).1)
  rw [hz, srcPosition_fst]

include hz in
/-- The refined source parameters of an arrangement are the permuted segment parameters. -/
theorem srcParam_heq (t : Fin m → ℂ) :
    HEq (refinedParameter (arrShape n hA) (arrRefinement n hA) (arrSourceOffsets n k hA)
        (arrCentre k t))
      (permutedParameter (B := segmentShape n k) z (segmentParameter k t)) := by
  refine param_heq_of_length (flatten_arrShape_length n hA) _ _ fun q => ?_
  obtain ⟨⟨g, r⟩, rfl⟩ := ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).surjective q
  have hL : refinedParameter (arrShape n hA) (arrRefinement n hA) (arrSourceOffsets n k hA)
      (arrCentre k t) ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩) =
      arrCentre k t g + ((arrSourceOffsets n k hA g r : ℝ) : ℂ) := by
    show arrCentre k t (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm
        ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩)).1 +
      ((arrSourceOffsets n k hA (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm
        ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩)).1
        (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm
          ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) ⟨g, r⟩)).2 : ℝ) : ℂ) = _
    rw [Equiv.symm_apply_apply]
  change _ = segmentParameter k t (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) _))
  unfold segmentParameter
  rw [hz, hL]
  have hs := srcPosition_flattenBlockEquiv n hA g r
  rw [hs.2, hs.1]
  have hv := hA.valid g
  unfold arrCentre arrSourceOffsets itemSourceOffsets
  rw [Nat.cast_sub hv.1]
  push_cast
  ring

end SourceData

section Merge

variable {m : ℕ}

/-- An item `(i, lo, lo)` followed by `(i, lo + 1, hi)` has the members of `(i, lo, hi)`. -/
theorem itemSrcList_merge (i : Fin m) (lo hi : ℕ) (h : lo ≤ hi) :
    itemSrcList (i, lo, lo) ++ itemSrcList (i, lo + 1, hi) = itemSrcList (i, lo, hi) := by
  unfold itemSrcList itemLen
  dsimp only
  rw [← List.map_append]
  congr 1
  rw [show lo + 1 - lo = 1 by omega, show hi + 1 - lo = 1 + (hi + 1 - (lo + 1)) by omega]
  exact List.range'_append_1

/-- A merge keeps the members in source order. -/
theorem flatten_itemSrcList_merge (L R : List (Fin m × ℕ × ℕ)) (i : Fin m) (lo hi : ℕ)
    (h : lo ≤ hi) :
    ((L ++ (i, lo, lo) :: (i, lo + 1, hi) :: R).map itemSrcList).flatten =
      ((L ++ (i, lo, hi) :: R).map itemSrcList).flatten := by
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    ← List.append_assoc, itemSrcList_merge i lo hi h]

end Merge

end Langlands.NormalizedIntertwining
