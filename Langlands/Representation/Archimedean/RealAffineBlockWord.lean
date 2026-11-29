import Langlands.Representation.Archimedean.RealAffineBlockCrossing
import Langlands.Representation.Archimedean.RealStandardIrreducibleCriterionReduction

/-! # Finite affine crossing words of real standard blocks -/

noncomputable section

open Filter Langlands.LocalFactor.Archimedean
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealAffineBlockCrossing

open InductionStages RealAffineCharacterCrossing RealExponentDeformation

variable {n : ℕ} {ds es fs : List (RealBlock × ℂ)}

/-- The compact-finite base of a list carrying deformation slopes. -/
abbrev markedKF (n : ℕ) (ds : List (RealBlock × ℂ)) := KF n (ds.map Prod.fst)

/-- Identify the two ways of forming the base carrier by concatenating a marked window. -/
def ambientEquiv (n : ℕ) (pre mid post : List (RealBlock × ℂ)) :
    ambientKF n pre mid post ≃ₗ[ℂ] markedKF n (pre ++ mid ++ post) :=
  LinearEquiv.ofEq _ _ (by simp only [ambientKF, markedKF, List.map_append])

private theorem ambientEquiv_map_kRep (pre mid post : List (RealBlock × ℂ))
    (k : unitaryCompact ℝ n) (f : ambientKF n pre mid post) :
    ambientEquiv n pre mid post (kRep n _ k f) = kRep n _ k (ambientEquiv n pre mid post f) := by
  apply Subtype.ext
  rfl

private theorem rank_append_marked {pre mid post : List (RealBlock × ℂ)} {r : ℕ}
    (hr : realRank (mid.map Prod.fst) = r)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) :
    realRank ((pre ++ mid ++ post).map Prod.fst) = n := by
  simpa only [List.map_append, realRank_append', hr, Nat.add_assoc] using hn

/-- The affine action associated to the slopes of a whole marked list. -/
abbrev markedLie (hd : realRank (ds.map Prod.fst) = n) :=
  affineLie (isExponentShift_shiftedBlocks ds hd 1)

private theorem ambientEquiv_map_affineLie {pre mid post : List (RealBlock × ℂ)} {r : ℕ}
    (hr : realRank (mid.map Prod.fst) = r)
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n)
    (z : ℂ) (X : Matrix (Fin n) (Fin n) ℝ) (f : ambientKF n pre mid post) :
    ambientEquiv n pre mid post (affineLie (stagedShift hn hr 1) z X f) =
      markedLie (rank_append_marked hr hn) z X (ambientEquiv n pre mid post f) := by
  have h : ambientKF n pre mid post ≤ markedKF n (pre ++ mid ++ post) := by
    simp only [ambientKF, markedKF, List.map_append, le_refl]
  exact inclusion_map_affineLie (stagedShift hn hr 1)
    (isExponentShift_shiftedBlocks _ (rank_append_marked hr hn) 1) h le_rfl z X f

/-- The identities for an affine family and its regularized opposite on marked
standard modules. -/
def IsAffineReciprocal (hd : realRank (ds.map Prod.fst) = n) (he : realRank (es.map Prod.fst) = n)
    (T : ℂ → markedKF n ds →ₗ[ℂ] markedKF n es)
    (S : ℂ → markedKF n es →ₗ[ℂ] markedKF n ds) (q : ℕ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ),
    (∀ k f, T z (kRep n _ k f) = kRep n _ k (T z f)) ∧
    (∀ k f, S z (kRep n _ k f) = kRep n _ k (S z f)) ∧
    (∀ X f, T z (markedLie hd z X f) = markedLie he z X (T z f)) ∧
    (∀ X f, S z (markedLie he z X f) = markedLie hd z X (S z f)) ∧
    (S z).comp (T z) = (z ^ q) • LinearMap.id ∧ (T z).comp (S z) = (z ^ q) • LinearMap.id

namespace IsAffineReciprocal

theorem identity (hd : realRank (ds.map Prod.fst) = n) :
    IsAffineReciprocal hd hd (fun _ => LinearMap.id) (fun _ => LinearMap.id) 0 := by
  exact Filter.Eventually.of_forall fun z => by simp

theorem comp {hd : realRank (ds.map Prod.fst) = n} {he : realRank (es.map Prod.fst) = n}
    {hf : realRank (fs.map Prod.fst) = n}
    {T : ℂ → markedKF n ds →ₗ[ℂ] markedKF n es} {S : ℂ → markedKF n es →ₗ[ℂ] markedKF n ds}
    {U : ℂ → markedKF n es →ₗ[ℂ] markedKF n fs} {V : ℂ → markedKF n fs →ₗ[ℂ] markedKF n es}
    {q k : ℕ} (h : IsAffineReciprocal hd he T S q) (h' : IsAffineReciprocal he hf U V k) :
    IsAffineReciprocal hd hf (fun z => (U z).comp (T z)) (fun z => (S z).comp (V z)) (q + k) := by
  filter_upwards [h, h'] with z hz hz'
  obtain ⟨hTk, hSk, hTl, hSl, hST, hTS⟩ := hz
  obtain ⟨hUk, hVk, hUl, hVl, hVU, hUV⟩ := hz'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k f
    simp only [LinearMap.comp_apply, hTk, hUk]
  · intro k f
    simp only [LinearMap.comp_apply, hVk, hSk]
  · intro X f
    simp only [LinearMap.comp_apply, hTl, hUl]
  · intro X f
    simp only [LinearMap.comp_apply, hVl, hSl]
  · ext f : 1
    change S z (((V z).comp (U z)) (T z f)) = z ^ (q + k) • f
    rw [hVU]
    change S z (z ^ k • T z f) = _
    rw [map_smul, show S z (T z f) = z ^ q • f from LinearMap.congr_fun hST f,
      smul_smul, pow_add, mul_comm (z ^ k)]
  · ext f : 1
    change U z (((T z).comp (S z)) (V z f)) = z ^ (q + k) • f
    rw [hTS]
    change U z (z ^ q • V z f) = _
    rw [map_smul, show U z (V z f) = z ^ k • f from LinearMap.congr_fun hUV f,
      smul_smul, pow_add]

end IsAffineReciprocal

namespace IsWordRestriction

variable {r : ℕ} {pre post xs ys : List (RealBlock × ℂ)} {w : CharacterWord r xs ys}
variable {hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n}
variable (h : IsWordRestriction w ds es pre post hn)

/-- The forward crossing on the carrier of the concatenated marked list. -/
def forwardMarked (z : ℂ) : markedKF n (pre ++ ds ++ post) →ₗ[ℂ] markedKF n (pre ++ es ++ post) :=
  (ambientEquiv n pre es post).toLinearMap.comp ((h.forward z).comp (ambientEquiv n pre ds post).symm.toLinearMap)

/-- The backward crossing on the carrier of the concatenated marked list. -/
def backwardMarked (z : ℂ) : markedKF n (pre ++ es ++ post) →ₗ[ℂ] markedKF n (pre ++ ds ++ post) :=
  (ambientEquiv n pre ds post).toLinearMap.comp ((h.backward z).comp (ambientEquiv n pre es post).symm.toLinearMap)

theorem isAffineReciprocal (hd : realRank (ds.map Prod.fst) = r) (he : realRank (es.map Prod.fst) = r) :
    IsAffineReciprocal (rank_append_marked hd hn) (rank_append_marked he hn)
      h.forwardMarked h.backwardMarked w.order := by
  filter_upwards [h.realAffineBlockCrossing hd he] with z hz
  obtain ⟨hFk, hBk, hFl, hBl, hBF, hFB⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k f
    obtain ⟨g, rfl⟩ := (ambientEquiv n pre ds post).surjective f
    rw [← ambientEquiv_map_kRep pre ds post]
    simp only [forwardMarked, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hFk, ambientEquiv_map_kRep]
  · intro k f
    obtain ⟨g, rfl⟩ := (ambientEquiv n pre es post).surjective f
    rw [← ambientEquiv_map_kRep pre es post]
    simp only [backwardMarked, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hBk, ambientEquiv_map_kRep]
  · intro X f
    obtain ⟨g, rfl⟩ := (ambientEquiv n pre ds post).surjective f
    rw [← ambientEquiv_map_affineLie hd hn]
    simp only [forwardMarked, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hFl, ambientEquiv_map_affineLie he hn]
  · intro X f
    obtain ⟨g, rfl⟩ := (ambientEquiv n pre es post).surjective f
    rw [← ambientEquiv_map_affineLie he hn]
    simp only [backwardMarked, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hBl, ambientEquiv_map_affineLie hd hn]
  · ext f : 1
    obtain ⟨g, rfl⟩ := (ambientEquiv n pre ds post).surjective f
    simp only [forwardMarked, backwardMarked, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [show h.backward z (h.forward z g) = z ^ w.order • g from LinearMap.congr_fun hBF g, map_smul]
  · ext f : 1
    obtain ⟨g, rfl⟩ := (ambientEquiv n pre es post).surjective f
    simp only [forwardMarked, backwardMarked, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [show h.forward z (h.backward z g) = z ^ w.order • g from LinearMap.congr_fun hFB g, map_smul]

end IsWordRestriction

/-- A word of adjacent block crossings whose endpoints are entire marked lists. -/
inductive BlockWord (n : ℕ) : List (RealBlock × ℂ) → List (RealBlock × ℂ) → Type
  | id (ds : List (RealBlock × ℂ)) (hd : realRank (ds.map Prod.fst) = n) : BlockWord n ds ds
  | adjacent (pre post : List (RealBlock × ℂ)) (a b : RealBlock) (s t : ℂ)
      (hn : realRank (pre.map Prod.fst) + (a.rank + b.rank) + realRank (post.map Prod.fst) = n)
      {xs ys : List (RealBlock × ℂ)} (w : CharacterWord (a.rank + b.rank) xs ys)
      (h : IsWordRestriction w (markedBlockPair a b s t) (markedBlockPair b a t s) pre post hn) :
      BlockWord n (pre ++ markedBlockPair a b s t ++ post) (pre ++ markedBlockPair b a t s ++ post)
  | comp {ds es fs : List (RealBlock × ℂ)} (u : BlockWord n ds es) (v : BlockWord n es fs) :
      BlockWord n ds fs

namespace BlockWord

theorem source_rank : {ds es : List (RealBlock × ℂ)} → BlockWord n ds es → realRank (ds.map Prod.fst) = n
  | _, _, .id _ hd => hd
  | _, _, .adjacent _ _ a b s t hn _ _ => rank_append_marked (realRank_markedBlockPair a b s t) hn
  | _, _, .comp u _ => u.source_rank

theorem target_rank : {ds es : List (RealBlock × ℂ)} → BlockWord n ds es → realRank (es.map Prod.fst) = n
  | _, _, .id _ hd => hd
  | _, _, .adjacent _ _ a b s t hn _ _ =>
    rank_append_marked ((realRank_markedBlockPair b a t s).trans (Nat.add_comm _ _)) hn
  | _, _, .comp _ v => v.target_rank

/-- Evaluate the word on the marked standard modules. -/
def forward (z : ℂ) : {ds es : List (RealBlock × ℂ)} → BlockWord n ds es →
    markedKF n ds →ₗ[ℂ] markedKF n es
  | _, _, .id _ _ => LinearMap.id
  | _, _, .adjacent _ _ _ _ _ _ _ _ h => h.forwardMarked z
  | _, _, .comp u v => (v.forward z).comp (u.forward z)

/-- Evaluate the opposite crossings in reverse order. -/
def backward (z : ℂ) : {ds es : List (RealBlock × ℂ)} → BlockWord n ds es →
    markedKF n es →ₗ[ℂ] markedKF n ds
  | _, _, .id _ _ => LinearMap.id
  | _, _, .adjacent _ _ _ _ _ _ _ _ h => h.backwardMarked z
  | _, _, .comp u v => (u.backward z).comp (v.backward z)

/-- The sum of the scalar reciprocal orders of the word. -/
def order : {ds es : List (RealBlock × ℂ)} → BlockWord n ds es → ℕ
  | _, _, .id _ _ => 0
  | _, _, .adjacent _ _ _ _ _ _ _ w _ => w.order
  | _, _, .comp u v => u.order + v.order

theorem isAffineReciprocal (u : BlockWord n ds es) :
    IsAffineReciprocal u.source_rank u.target_rank u.forward u.backward u.order := by
  induction u with
  | id ds hd => exact IsAffineReciprocal.identity hd
  | adjacent pre post a b s t hn w h =>
    exact h.isAffineReciprocal (realRank_markedBlockPair a b s t)
      ((realRank_markedBlockPair b a t s).trans (Nat.add_comm _ _))
  | comp u v hu hv => exact hu.comp hv

private theorem nonempty_of_perm_aux (h : ds.Perm es) : ∀ pre : List (RealBlock × ℂ),
    ((pre ++ ds).map Prod.snd).Nodup → realRank ((pre ++ ds).map Prod.fst) = n →
      Nonempty (BlockWord n (pre ++ ds) (pre ++ es)) := by
  induction h with
  | nil => exact fun pre _ hr => ⟨.id (pre ++ []) hr⟩
  | cons x h ih =>
    intro pre hs hr
    simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [x])
      (by simpa only [List.append_assoc, List.singleton_append] using hs)
      (by simpa only [List.append_assoc, List.singleton_append] using hr)
  | swap x y post =>
    intro pre hs hr
    rcases x with ⟨b, t⟩
    rcases y with ⟨a, s⟩
    have hs' : (s :: t :: post.map Prod.snd).Nodup := by
      rw [List.map_append, List.nodup_append] at hs
      exact hs.2.1
    have hst : s ≠ t := by
      intro he
      exact (List.nodup_cons.mp hs').1 (he.symm ▸ List.mem_cons_self)
    have hn : realRank (pre.map Prod.fst) + (a.rank + b.rank) + realRank (post.map Prod.fst) = n := by
      simpa only [List.map_append, List.map_cons, realRank_append', realRank_cons, Nat.add_assoc] using hr
    obtain ⟨xs, ys, w, hw⟩ := realAffineAdjacentBlockCrossing pre post a b s t hst hn
    refine ⟨?_⟩
    simpa only [List.append_assoc, markedBlockPair, List.cons_append, List.nil_append] using
      BlockWord.adjacent pre post a b s t hn w hw
  | trans h₁ h₂ ih₁ ih₂ =>
    intro pre hs hr
    have hp := (List.Perm.refl pre).append h₁
    obtain ⟨u⟩ := ih₁ pre hs hr
    obtain ⟨v⟩ := ih₂ pre ((hp.map Prod.snd).nodup_iff.mp hs) (realRank_perm (hp.map Prod.fst) |>.symm.trans hr)
    exact ⟨u.comp v⟩

/-- Every permutation of a list with distinct slopes is realized by a word. -/
def RealAffineBlockWordStatement : Prop :=
  ds.Perm es → (ds.map Prod.snd).Nodup → realRank (ds.map Prod.fst) = n → Nonempty (BlockWord n ds es)

theorem realAffineBlockWord : RealAffineBlockWordStatement (n := n) (ds := ds) (es := es) := by
  intro h hs hr
  exact nonempty_of_perm_aux h [] hs hr

end BlockWord

/-- Assign successive integer slopes, starting at a prescribed index. -/
def markFrom (i : ℕ) : List RealBlock → List (RealBlock × ℂ)
  | [] => []
  | b :: ds => (b, (i : ℂ)) :: markFrom (i + 1) ds

@[simp]
theorem map_fst_markFrom (i : ℕ) (bs : List RealBlock) : (markFrom i bs).map Prod.fst = bs := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp only [markFrom, List.map_cons, ih]

private theorem map_snd_markFrom (i : ℕ) (bs : List RealBlock) :
    (markFrom i bs).map Prod.snd = (List.range' i bs.length).map (fun j : ℕ => (j : ℂ)) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp only [markFrom, List.map_cons, List.length_cons, List.range'_succ, ih]

theorem nodup_slopes_markFrom (i : ℕ) (bs : List RealBlock) : ((markFrom i bs).map Prod.snd).Nodup := by
  rw [map_snd_markFrom]
  exact List.Nodup.map Nat.cast_injective (by simp [List.nodup_range'])

/-- The full reversal of any real standard list is realized by a reciprocal affine word. -/
theorem nonempty_reverse_word (bs : List RealBlock) (h : realRank bs = n) :
    Nonempty (BlockWord n (markFrom 0 bs) (markFrom 0 bs).reverse) :=
  BlockWord.realAffineBlockWord (List.reverse_perm _).symm (nodup_slopes_markFrom 0 bs) (by simpa using h)

end Langlands.Archimedean.RealAffineBlockCrossing
