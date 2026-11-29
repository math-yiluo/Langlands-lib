import Langlands.Representation.Archimedean.RealAffineCrossingWindows

/-! # Affine crossings on real standard blocks -/

noncomputable section

open Filter Langlands.LocalFactor.Archimedean
open scoped TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealAffineBlockCrossing

open InductionStages RealAffineCharacterCrossing RealAffineCrossingWindows
open RealExponentDeformation RealRecurrentCrossingWords
open RealCharacterInducedSwap (chA chB lCD lDC lP lQ)
open RealInducedSwapGeneric (source expanded)

variable {n r : ℕ}

private theorem inclusion_map_lie {ds es : List RealBlock} (h : KF n ds ≤ KF n es)
    (X : Matrix (Fin n) (Fin n) ℝ) (f : KF n ds) :
    Submodule.inclusion h (realStandardLie n ds (1 ⊗ₜ X) f) =
      realStandardLie n es (1 ⊗ₜ X) (Submodule.inclusion h f) := by
  apply Subtype.ext
  rw [Submodule.coe_inclusion, realStandardLie_one_tmul_apply_coe,
    realStandardLie_one_tmul_apply_coe, Submodule.coe_inclusion]

private theorem inclusion_map_compactEquiv {ds es ds' es' : List RealBlock}
    {a b : Fin n → ℂ} {z : ℂ}
    (hd : IsExponentShift n ds ds' a z) (he : IsExponentShift n es es' b z)
    (h : KF n ds ≤ KF n es) (h' : KF n ds' ≤ KF n es') (f : KF n ds) :
    he.compactEquiv (Submodule.inclusion h f) = Submodule.inclusion h' (hd.compactEquiv f) := by
  apply ext_of_eqOn
  exact (compactEquiv_eqOn he.rank he.rank' he.forward he.backward (Submodule.inclusion h f)).trans
    (compactEquiv_eqOn hd.rank hd.rank' hd.forward hd.backward f).symm

/-- An inclusion that preserves functions at the base and at the unit shift
intertwines the affine Lie operators at every parameter. -/
theorem inclusion_map_affineLie {ds es ds' es' : List RealBlock} {a b : Fin n → ℂ}
    (hd : IsExponentShift n ds ds' a 1) (he : IsExponentShift n es es' b 1)
    (h : KF n ds ≤ KF n es) (h' : KF n ds' ≤ KF n es')
    (z : ℂ) (X : Matrix (Fin n) (Fin n) ℝ) (f : KF n ds) :
    Submodule.inclusion h (affineLie hd z X f) =
      affineLie he z X (Submodule.inclusion h f) := by
  have ht : Submodule.inclusion h (hd.transportedLie X f) =
      he.transportedLie X (Submodule.inclusion h f) := by
    apply he.compactEquiv.injective
    rw [inclusion_map_compactEquiv hd he h h']
    simp only [IsExponentShift.transportedLie, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rw [inclusion_map_compactEquiv hd he h h', inclusion_map_lie]
  simp only [affineLie, lieIncrement, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, map_add, map_smul, map_sub, inclusion_map_lie, ht]

variable {pre post ds es xs ys : List (RealBlock × ℂ)}

/-- The base compact-finite space of a marked window with its surrounding lists. -/
abbrev ambientKF (n : ℕ) (pre mid post : List (RealBlock × ℂ)) :=
  KF n (pre.map Prod.fst ++ mid.map Prod.fst ++ post.map Prod.fst)

/-- Conditions for restricting a character word and its reverse to the two
unexpanded standard models. -/
structure IsWordRestriction (w : CharacterWord r xs ys)
    (ds es pre post : List (RealBlock × ℂ))
    (hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n) : Prop where
  source_le : ambientKF n pre ds post ≤ ambientKF n pre xs post
  target_le : ambientKF n pre es post ≤ ambientKF n pre ys post
  shifted_source_le : ∀ z, KF n (shiftedBlocks (pre ++ ds ++ post) z) ≤ KF n (shiftedBlocks (pre ++ xs ++ post) z)
  shifted_target_le : ∀ z, KF n (shiftedBlocks (pre ++ es ++ post) z) ≤ KF n (shiftedBlocks (pre ++ ys ++ post) z)
  lands : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f : ambientKF n pre ds post,
    (w.stagedMap pre post hn z (Submodule.inclusion source_le f) :
      Langlands.GeneralLinear n ℝ → ℂ) ∈ ambientKF n pre es post
  reverse_lands : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f : ambientKF n pre es post,
    (w.reverse.stagedMap pre post hn z (Submodule.inclusion target_le f) :
      Langlands.GeneralLinear n ℝ → ℂ) ∈ ambientKF n pre ds post

private def restrictMap {S T S' T' : Submodule ℂ (Langlands.GeneralLinear n ℝ → ℂ)}
    (hS : S ≤ S') (A : S' →ₗ[ℂ] T') : S →ₗ[ℂ] T := by
  classical
  exact if h : ∀ f : S, (A (Submodule.inclusion hS f) : Langlands.GeneralLinear n ℝ → ℂ) ∈ T
    then (T'.subtype.comp (A.comp (Submodule.inclusion hS))).codRestrict T h
    else 0

private theorem inclusion_restrictMap {S T S' T' : Submodule ℂ (Langlands.GeneralLinear n ℝ → ℂ)}
    (hS : S ≤ S') (hT : T ≤ T') (A : S' →ₗ[ℂ] T')
    (h : ∀ f : S, (A (Submodule.inclusion hS f) : Langlands.GeneralLinear n ℝ → ℂ) ∈ T)
    (f : S) :
    Submodule.inclusion hT (restrictMap hS A f) = A (Submodule.inclusion hS f) := by
  rw [restrictMap, dite_eq_left h]
  rfl

namespace IsWordRestriction

variable {w : CharacterWord r xs ys}
variable {hn : realRank (pre.map Prod.fst) + r + realRank (post.map Prod.fst) = n}
variable (h : IsWordRestriction w ds es pre post hn)

/-- The restricted word on the unexpanded standard models. -/
def forward (z : ℂ) : ambientKF n pre ds post →ₗ[ℂ] ambientKF n pre es post :=
  restrictMap h.source_le (w.stagedMap pre post hn z)

/-- The restricted word of opposite crossings in reverse order. -/
def backward (z : ℂ) : ambientKF n pre es post →ₗ[ℂ] ambientKF n pre ds post :=
  restrictMap h.target_le (w.reverse.stagedMap pre post hn z)

theorem eventually_inclusions : ∀ᶠ z in 𝓝 (0 : ℂ),
    (∀ f, Submodule.inclusion h.target_le (h.forward z f) =
      w.stagedMap pre post hn z (Submodule.inclusion h.source_le f)) ∧
    (∀ f, Submodule.inclusion h.source_le (h.backward z f) =
      w.reverse.stagedMap pre post hn z (Submodule.inclusion h.target_le f)) := by
  filter_upwards [h.lands, h.reverse_lands] with z hz hz'
  exact ⟨inclusion_restrictMap h.source_le h.target_le _ hz,
    inclusion_restrictMap h.target_le h.source_le _ hz'⟩

/-- The restricted pair preserves the compact and affine Lie actions and
composes to the parameter to the reciprocal order in either direction. -/
def RealAffineBlockCrossingStatement (hd : realRank (ds.map Prod.fst) = r)
    (he : realRank (es.map Prod.fst) = r) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ),
    (∀ k f, h.forward z (kRep n _ k f) = kRep n _ k (h.forward z f)) ∧
    (∀ k f, h.backward z (kRep n _ k f) = kRep n _ k (h.backward z f)) ∧
    (∀ X f, h.forward z (affineLie (stagedShift hn hd 1) z X f) =
      affineLie (stagedShift hn he 1) z X (h.forward z f)) ∧
    (∀ X f, h.backward z (affineLie (stagedShift hn he 1) z X f) =
      affineLie (stagedShift hn hd 1) z X (h.backward z f)) ∧
    (h.backward z).comp (h.forward z) = (z ^ w.order) • LinearMap.id ∧
    (h.forward z).comp (h.backward z) = (z ^ w.order) • LinearMap.id

theorem realAffineBlockCrossing (hd : realRank (ds.map Prod.fst) = r)
    (he : realRank (es.map Prod.fst) = r) : h.RealAffineBlockCrossingStatement hd he := by
  filter_upwards [h.eventually_inclusions, w.eventually_map_affineLie pre post hn,
    w.reverse.eventually_map_affineLie pre post hn,
    w.eventually_reverse_stagedMap pre post hn, w.eventually_stagedMap_reverse pre post hn]
      with z hi hf hg hgf hfg
  obtain ⟨hF, hG⟩ := hi
  have hds := inclusion_map_affineLie (stagedShift hn hd 1) (stagedShift hn w.source_rank 1)
    h.source_le (h.shifted_source_le 1) z
  have hes := inclusion_map_affineLie (stagedShift hn he 1) (stagedShift hn w.target_rank 1)
    h.target_le (h.shifted_target_le 1) z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k f
    apply Submodule.inclusion_injective h.target_le
    rw [hF, inclusion_map_kRep, inclusion_map_kRep, hF, w.stagedMap_kRep]
  · intro k f
    apply Submodule.inclusion_injective h.source_le
    rw [hG, inclusion_map_kRep, inclusion_map_kRep, hG, w.reverse.stagedMap_kRep]
  · intro X f
    apply Submodule.inclusion_injective h.target_le
    rw [hF, hds, hes, hF, hf]
  · intro X f
    apply Submodule.inclusion_injective h.source_le
    rw [hG, hes, hds, hG]
    exact hg X _
  · ext f : 1
    apply Submodule.inclusion_injective h.source_le
    rw [LinearMap.comp_apply, hG, hF, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    exact LinearMap.congr_fun hgf _
  · ext f : 1
    apply Submodule.inclusion_injective h.target_le
    rw [LinearMap.comp_apply, hF, hG, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    exact LinearMap.congr_fun hfg _

include h in
/-- Exchange the two standard models and use the opposite crossing word. -/
theorem reverse : IsWordRestriction w.reverse es ds pre post hn where
  source_le := h.target_le
  target_le := h.source_le
  shifted_source_le := h.shifted_target_le
  shifted_target_le := h.shifted_source_le
  lands := h.reverse_lands
  reverse_lands := by simpa only [CharacterWord.reverse_reverse] using h.lands

end IsWordRestriction

/-- The two marked blocks in an adjacent crossing. -/
abbrev markedBlockPair (a b : RealBlock) (s t : ℂ) : List (RealBlock × ℂ) := [(a, s), (b, t)]

@[simp]
theorem realRank_markedBlockPair (a b : RealBlock) (s t : ℂ) :
    realRank ((markedBlockPair a b s t).map Prod.fst) = a.rank + b.rank := by
  simp only [markedBlockPair, List.map_cons, List.map_nil, realRank_cons, realRank_nil, Nat.add_zero]

variable (pre post)

local notation "P" => pre.map Prod.fst
local notation "Q" => post.map Prod.fst

private theorem mixedRestriction (c : RealCharacterData) (d : ComplexCharacterData)
    (s t : ℂ) (hst : s ≠ t) (hn : realRank P + 3 + realRank Q = n) :
    IsWordRestriction (characterFirstCrossings c d s t hst)
      (markedBlockPair (.character c) (.induced d) s t)
      (markedBlockPair (.induced d) (.character c) t s) pre post hn where
  source_le := characterFirst_le_expanded_inStages c d P Q
  target_le := inducedFirst_le_expanded_inStages c d P Q
  shifted_source_le z := by
    let c' := shiftCharacter (z * s) c
    let d' := ComplexBlock.twist (z * t) d
    have hs : shiftedBlocks (markedBlockPair (.character c) (.induced d) s t) z = lCD c' d' := rfl
    have he : shiftedBlocks (markedCharacterFirst c d s t) z = lP c' d' := by
      change [.character c', .character (shiftCharacter (z * t) (chA d)),
        .character (shiftCharacter (z * t) (chB d))] = lP c' d'
      rw [← chA_twist, ← chB_twist]
    simpa only [shiftedBlocks_append, hs, he] using
      (characterFirst_le_expanded_inStages c' d' (shiftedBlocks pre z) (shiftedBlocks post z) (n := n))
  shifted_target_le z := by
    let c' := shiftCharacter (z * s) c
    let d' := ComplexBlock.twist (z * t) d
    have hs : shiftedBlocks (markedBlockPair (.induced d) (.character c) t s) z = lDC c' d' := rfl
    have he : shiftedBlocks (markedInducedFirst c d s t) z = lQ c' d' := by
      change [.character (shiftCharacter (z * t) (chA d)),
        .character (shiftCharacter (z * t) (chB d)), .character c'] = lQ c' d'
      rw [← chA_twist, ← chB_twist]
    simpa only [shiftedBlocks_append, hs, he] using
      (inducedFirst_le_expanded_inStages c' d' (shiftedBlocks pre z) (shiftedBlocks post z) (n := n))
  lands := eventually_fixedCharacterFirstWord_mem c d s t pre post hst hn
  reverse_lands := eventually_fixedInducedFirstWord_mem c d s t pre post hst hn

private theorem shifted_inducedPair_le_expanded (d e : ComplexCharacterData) (s t z : ℂ) :
    KF n (shiftedBlocks (pre ++ markedBlockPair (.induced d) (.induced e) s t ++ post) z) ≤
      KF n (shiftedBlocks (pre ++ markedInducedPair d e s t ++ post) z) := by
  let d' := ComplexBlock.twist (z * s) d
  let e' := ComplexBlock.twist (z * t) e
  have hs : shiftedBlocks (markedBlockPair (.induced d) (.induced e) s t) z = source d' e' := rfl
  have he : shiftedBlocks (markedInducedPair d e s t) z = expanded d' e' := by
    change [.character (shiftCharacter (z * s) (chA d)), .character (shiftCharacter (z * s) (chB d)),
      .character (shiftCharacter (z * t) (chA e)), .character (shiftCharacter (z * t) (chB e))] = expanded d' e'
    simp only [← chA_twist, ← chB_twist, expanded, d', e']
  simpa only [shiftedBlocks_append, hs, he] using
    (inducedPair_le_expanded_inStages (shiftedBlocks pre z) (shiftedBlocks post z) d' e' (n := n))

private theorem inducedRestriction (d e : ComplexCharacterData)
    (s t : ℂ) (hst : s ≠ t) (hn : realRank P + 4 + realRank Q = n) :
    IsWordRestriction (inducedPairCrossings d e s t hst)
      (markedBlockPair (.induced d) (.induced e) s t)
      (markedBlockPair (.induced e) (.induced d) t s) pre post hn where
  source_le := inducedPair_le_expanded_inStages P Q d e
  target_le := inducedPair_le_expanded_inStages P Q e d
  shifted_source_le := shifted_inducedPair_le_expanded pre post d e s t
  shifted_target_le := shifted_inducedPair_le_expanded pre post e d t s
  lands := by
    filter_upwards [realAffineInducedPairLanding d e s t pre post hst hn] with z hz f
    exact (hz f).1
  reverse_lands := by
    filter_upwards [realAffineInducedPairLanding e d t s pre post hst.symm hn] with z hz f
    exact (hz f).2

/-- Every adjacent pair of distinct-slope real standard blocks admits a
character word that can be restricted in both directions. -/
def RealAffineAdjacentBlockCrossingStatement : Prop :=
  ∀ (a b : RealBlock) (s t : ℂ), s ≠ t →
    ∀ (hn : realRank P + (a.rank + b.rank) + realRank Q = n),
      ∃ (xs ys : List (RealBlock × ℂ)) (w : CharacterWord (a.rank + b.rank) xs ys),
        IsWordRestriction w (markedBlockPair a b s t) (markedBlockPair b a t s) pre post hn

theorem realAffineAdjacentBlockCrossing : RealAffineAdjacentBlockCrossingStatement (n := n) pre post := by
  intro a b s t hst hn
  cases a with
  | character c =>
    cases b with
    | character d =>
      let w : CharacterWord 2 (markedBlockPair (.character c) (.character d) s t)
          (markedBlockPair (.character d) (.character c) t s) :=
        .cons (p := []) (q := []) (a := c) (b := d) rfl hst (.nil _ rfl)
      exact ⟨_, _, w, le_rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl,
        Filter.Eventually.of_forall fun z f => (w.stagedMap pre post hn z f).2,
        Filter.Eventually.of_forall fun z f => (w.reverse.stagedMap pre post hn z f).2⟩
    | induced d => exact ⟨_, _, _, mixedRestriction pre post c d s t hst hn⟩
  | induced d =>
    cases b with
    | character c => exact ⟨_, _, _, (mixedRestriction pre post c d t s hst.symm hn).reverse⟩
    | induced e => exact ⟨_, _, _, inducedRestriction pre post d e s t hst hn⟩

end Langlands.Archimedean.RealAffineBlockCrossing
