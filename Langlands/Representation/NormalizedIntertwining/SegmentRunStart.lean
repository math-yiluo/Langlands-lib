import Langlands.Representation.NormalizedIntertwining.SegmentRunMoves

/-!
# The start of the recursion: single members in order of decreasing exponents

For the arrangement of single members listed with weakly decreasing real exponents, the items
invariant holds: the inner reversals are identities, so the item embedding is onto, and the
normalized operator `N(y, w₁ δ)` putting the members in that order is bijective at `t₀`, since
under hypothesis (a) its inversion gaps have real parts in `(-1, 0]`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Images

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

theorem blockImageIncl_surjective {n : ℕ} (D : BlockShape n) (ρ : Blocks.{uF, uV} T D)
    (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    (hQ : Function.Surjective (Q.value (fun j => (u j : ℂ)))) :
    Function.Surjective (blockImageIncl T D ρ σ u Q) := by
  let := T.topology
  intro y
  obtain ⟨z, hz⟩ := hQ ((yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))) y)
  refine ⟨⟨y, (yEquiv T D ρ u).symm z, ?_⟩, rfl⟩
  change (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))).symm
    (Q.value (fun j => (u j : ℂ)) ((yEquiv T D ρ u) ((yEquiv T D ρ u).symm z))) = y
  rw [Representation.Equiv.apply_symm_apply, hz, Representation.Equiv.symm_apply_apply]

end Images

section Value

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {ι κ : Type} [Fintype ι] [Fintype κ]
  {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

theorem RationalFamily.value_affineRestrict (P : RationalFamily π π' θ θ')
    (θ₀ : (κ → ℂ) → ι → ℂ) (c : ι → ℂ) (n : ι → κ → ℤ)
    (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (hreg : ∃ s, P.IsRegularAt (θ₀ s)) (t : κ → ℂ) :
    (P.affineRestrict θ₀ c n hθ₀ hreg).value t = P.value (θ₀ t) := by
  unfold RationalFamily.value
  rw [RationalFamily.denAt_affineRestrict]
  rfl

end Value

section Embedding

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} T (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- If every inner value is onto, the reversal embedding is onto. -/
theorem reversalEmb_surjective
    (hQ : ∀ g, Function.Surjective ((Q g).value (fun j => (v g j : ℂ)))) (t : Fin B.length → ℂ) :
    Function.Surjective (reversalEmb.{uF, uV} T B S δ σ v Q t) := by
  let := T.topology
  have h1 := inducedBlockMap_surjective (B := B) (π := localImage T B S δ σ v Q)
    (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
    (fun g => localImageIncl T B S δ σ v Q g)
    (fun g => blockImageIncl_surjective T (S g) (δ g) (σ g) (v g) (Q g) (hQ g)) t
  have h2 := (refinementSourceEquiv T B (blockDiagonalRefinement B S σ)
      (refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t
      (fun _ => Iso.refl _)).surjective
  have h3 := (blockDiagonalTargetCast T B S δ σ (shiftedInner B S v t)).surjective
  exact h3.comp (h2.comp h1)

end Embedding

section Start

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)

local notation "𝕋" => F.canonicalTopologicalData

/-- Under gaps of real part in `(-1, 1)`, a normalized operator on the datum `w₁ (δ, λ(t))` has
a restricted presentation along `t ↦ w₁ λ(t)` (`t ∈ ℂ^m`) regular at `t₀` whose value at `t₀`
is bijective. -/
theorem exists_segLine_bijective (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (π : letI := (𝕋).topology;
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
    (x : Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length)) (t₀ : Fin m → ℂ)
    (hs : ∀ ij ∈ permutationInversions (permutedShape (segmentShape n k) w₁).length x,
      |(permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) ij.1 -
        permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) ij.2).re| < 1) :
    ∃ X : RationalFamily (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
        (permutedBlocks x (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
        (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
        (fun t => permutedParameter x
          (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))),
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν x
          (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
        (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) X ∧
      X.IsRegularAt t₀ ∧ Function.Bijective (X.value t₀) := by
  obtain ⟨P, hP, hreg⟩ := normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν
    (permutedBlocks w₁ (segmentBlocks 𝕋 k π)) (fun _ => hπ _) x _
    (fun ij hij => (abs_lt.mp (hs ij hij)).1)
  have hv := RationalFamily.value_affineRestrict P
    (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
    (segLineConst n k w₁) (segLineCoeff n k w₁) (segLine_affine n k w₁) ⟨t₀, hreg⟩ t₀
  have hd := RationalFamily.denAt_affineRestrict P
    (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
    (segLineConst n k w₁) (segLineCoeff n k w₁) (segLine_affine n k w₁) ⟨t₀, hreg⟩ t₀
  refine ⟨P.affineRestrict (fun t => permutedParameter (B := segmentShape n k) w₁
    (segmentParameter k t)) (segLineConst n k w₁) (segLineCoeff n k w₁) (segLine_affine n k w₁)
    ⟨t₀, hreg⟩, ⟨P, hP, P.isRestrictionOf_affineRestrict _ _ _ _ _⟩, ?_, ?_⟩
  · unfold RationalFamily.IsRegularAt
    rw [hd]
    exact hreg
  · rw [hv]
    exact normalizedValue_bijective_of_abs_lt_one hcoc htemp ψ ν _ (fun _ => hπ _) x _ hs _
      ⟨P, hP, hreg, rfl⟩

/-- The value of the reversal of a single member is bijective. -/
theorem single_value_bijective (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (π : letI := (𝕋).topology;
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks 𝕋 n π x)
      (permutedBlocks Fin.revPerm (itemBlocks 𝕋 n π x)) id (permutedParameter Fin.revPerm))
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (x : Fin m × ℕ × ℕ) (hx : x.2.1 = x.2.2) :
    Function.Bijective ((Qi x).value (fun j => (itemSourceOffsets n x j : ℂ))) :=
  normalizedValue_bijective_of_abs_lt_one hcoc htemp ψ ν (itemBlocks 𝕋 n π x) (fun _ => hπ x.1)
    Fin.revPerm _ (fun ij hij => by
      exfalso
      have h := ((mem_permutationInversions_iff _ _ _).mp hij).1
      have h2 : (ij.2 : ℕ) < itemLen x := ij.2.isLt
      have h1 : (ij.1 : ℕ) < ij.2 := h
      unfold itemLen at h2
      omega) _ ⟨Qi x, hQi x, hQv x, rfl⟩

omit [Fact p.Prime] in
theorem tgtList_singles (S : List (Fin m × ℕ)) : tgtList (S.map SegmentData.singleItem) = S := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    change itemTgtList (SegmentData.singleItem u) ++ tgtList (S.map SegmentData.singleItem) = u :: S
    rw [ih, SegmentData.singleItem, itemTgtList_single]
    rfl

omit [Fact p.Prime] in
theorem segMember_arrPerm {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)
    (s : Fin (∑ i, (k i + 1))) :
    segMember n hA (arrPerm n hA s) =
      (((segmentPosition k).symm s).1, (((segmentPosition k).symm s).2 : ℕ)) := by
  obtain ⟨q, hq⟩ := (arrPosition n hA).surjective ((segmentPosition k).symm s)
  have hs : s = segmentPosition k (arrPosition n hA q) := by rw [hq, Equiv.apply_symm_apply]
  rw [hs, arrPerm_apply_arrPosition, Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 4000000 in
/-- The items invariant for single members listed with weakly decreasing real exponents. -/
theorem segmentRunInvariant_start (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (π : letI := (𝕋).topology;
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks 𝕋 n π x)
      (permutedBlocks Fin.revPerm (itemBlocks 𝕋 n π x)) id (permutedParameter Fin.revPerm))
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (w₁ : Equiv.Perm (Fin (segmentShape n k).length)) (t₀ : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (permutedShape (segmentShape n k) w₁).length, j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₁ -
        permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₂).re)
    (S : List (Fin m × ℕ)) (hA : IsArrangement k (S.map SegmentData.singleItem))
    (hS : S.Pairwise fun u v => (k v.1 : ℝ) / 2 - (v.2 : ℝ) + (t₀ v.1).re ≤
      (k u.1 : ℝ) / 2 - (u.2 : ℝ) + (t₀ u.1).re) :
    SegmentRunInvariant.{uF, uV} ψ ν n k π Qi hA w₁ t₀ (arrY n hA w₁) (arrY_spec n hA w₁) := by
  have hl : List.ofFn (segMember n hA) = S := (ofFn_segMember n hA).trans (tgtList_singles S)
  have hlen : S.length = ∑ i, (k i + 1) := by rw [← hl, List.length_ofFn]
  have hget (q : Fin (∑ i, (k i + 1))) : S[(q : ℕ)]'(by rw [hlen]; exact q.isLt) =
      segMember n hA q := by
    have h := congrArg (fun l : List (Fin m × ℕ) => l[(q : ℕ)]?) hl
    rw [List.getElem?_ofFn, dite_eq_left q.isLt, List.getElem?_eq_getElem (by rw [hlen]; exact q.isLt)]
      at h
    exact (Option.some.inj h).symm
  have hm (c : Fin (permutedShape (segmentShape n k) w₁).length) :
      segMember n hA ((arrY n hA w₁) c) =
        (((segmentPosition k).symm (w₁⁻¹ c)).1, (((segmentPosition k).symm (w₁⁻¹ c)).2 : ℕ)) :=
    segMember_arrPerm n k hA (w₁⁻¹ c)
  have hgap : ∀ ij ∈ permutationInversions (permutedShape (segmentShape n k) w₁).length
      (arrY n hA w₁),
      |(permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) ij.1 -
        permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) ij.2).re| < 1 := by
    intro ij hij
    rw [mem_permutationInversions_iff] at hij
    obtain ⟨h1, h2⟩ := hij
    have hpw := List.pairwise_iff_getElem.mp hS ((arrY n hA w₁) ij.2 : ℕ) ((arrY n hA w₁) ij.1 : ℕ)
      (by rw [hlen]; exact ((arrY n hA w₁) ij.2).isLt)
      (by rw [hlen]; exact ((arrY n hA w₁) ij.1).isLt) h2
    have e1 : S[((arrY n hA w₁) ij.1 : ℕ)]'(by rw [hlen]; exact ((arrY n hA w₁) ij.1).isLt) =
        (((segmentPosition k).symm (w₁⁻¹ ij.1)).1, (((segmentPosition k).symm (w₁⁻¹ ij.1)).2 : ℕ)) :=
      (hget ((arrY n hA w₁) ij.1)).trans (hm ij.1)
    have e2 : S[((arrY n hA w₁) ij.2 : ℕ)]'(by rw [hlen]; exact ((arrY n hA w₁) ij.2).isLt) =
        (((segmentPosition k).symm (w₁⁻¹ ij.2)).1, (((segmentPosition k).symm (w₁⁻¹ ij.2)).2 : ℕ)) :=
      (hget ((arrY n hA w₁) ij.2)).trans (hm ij.2)
    rw [e1, e2] at hpw
    have hlow := ha ij.1 ij.2 h1
    change -1 < (segmentParameter k t₀ (w₁⁻¹ ij.1) - segmentParameter k t₀ (w₁⁻¹ ij.2)).re at hlow
    change |(segmentParameter k t₀ (w₁⁻¹ ij.1) - segmentParameter k t₀ (w₁⁻¹ ij.2)).re| < 1
    unfold segmentParameter at hlow ⊢
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hlow hpw ⊢
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨X, hX, hreg, hbij⟩ := exists_segLine_bijective.{uF, uV} ψ ν n k hcoc htemp π hπ w₁
    (arrY n hA w₁) t₀ hgap
  have hQs : ∀ g : Fin (arrShape n hA).length,
      Function.Surjective ((Qi (S.map SegmentData.singleItem)[g]).value
        (fun j => (arrSourceOffsets n k hA g j : ℂ))) := fun g =>
    (single_value_bijective.{uF, uV} ψ ν n hcoc htemp π hπ Qi hQi hQv _
      (by simp [SegmentData.singleItem])).2
  refine ⟨X, hX, hreg, fun t f => ?_, fun g => hbij.2 _⟩
  have hrs := reversalEmb_surjective.{uF, uV} 𝕋 (arrShape n hA) (arrRefinement n hA)
    (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
    (fun g => Qi (S.map SegmentData.singleItem)[g]) hQs (arrCentre k t)
  obtain ⟨g', hg'⟩ := hrs (inducedCast 𝕋 (arr_reversalTarget_shape n k w₁ hA).symm
    (arr_reversalTarget_blocks_heq.{uF, uV} n k π w₁ hA).symm
    (heq_apply_of_heq (arr_reversalTarget_shape n k w₁ hA).symm
      (arr_reversalTarget_param_heq n k w₁ hA).symm t) (X.num t f))
  exact ⟨g', eq_of_heq ((inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ (X.num t f)).symm.trans
    ((heq_of_eq hg').symm.trans (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w₁ hA
      (arrY n hA w₁) (arrY_spec n hA w₁) t g').symm))⟩

end Start

end Langlands.NormalizedIntertwining
