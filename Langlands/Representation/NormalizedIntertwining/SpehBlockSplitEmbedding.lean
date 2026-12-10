import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitDescent
import Langlands.Representation.NormalizedIntertwining.SegmentReversalImage
import Langlands.Representation.NormalizedIntertwining.SegmentReversalContinuation
import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Group.GL.InversionRoots
import Langlands.Representation.NormalizedIntertwining.SpehPairDominationInputs
import Langlands.Representation.Unramified.UnitaryPrincipalSeriesBlocks

/-!
# Embedding a Speh block into the product of two shorter ones

Mœglin–Waldspurger (1989), §I.6.3, printed p. 623, use the inclusion
`J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Inversions

/-- The inversions of `w₀ y`, `w₀` the order-reversing permutation, are the pairs that `y` keeps
in order, so the inversion counts of `w₀ y` and `y` add up to the number of pairs `i < j`. -/
theorem permutationInversionCount_revPerm_mul_add {L : ℕ} (y : Equiv.Perm (Fin L)) :
    permutationInversionCount L (Fin.revPerm * y) + permutationInversionCount L y =
      (Finset.univ.filter fun p : Fin L × Fin L => p.1 < p.2).card := by
  classical
  rw [permutationInversionCount_eq_card, permutationInversionCount_eq_card, add_comm,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun p : Fin L × Fin L => p.1 < p.2)
      (fun p : Fin L × Fin L => y p.2 < y p.1)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, not_lt.mpr h'.le⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, lt_of_le_of_ne (not_lt.mp h') fun he => ?_⟩
    exact (ne_of_lt h) (y.injective he)

/-- Writing `w₀ = τ (τ⁻¹ w₀)` is length-additive. -/
theorem permutationInversionCount_revPerm_split {L : ℕ} (τ : Equiv.Perm (Fin L)) :
    permutationInversionCount L (τ * (τ⁻¹ * Fin.revPerm)) =
      permutationInversionCount L τ + permutationInversionCount L (τ⁻¹ * Fin.revPerm) := by
  have h₁ := permutationInversionCount_revPerm_mul_add (L := L) 1
  have h₂ := permutationInversionCount_revPerm_mul_add (L := L) τ
  have hinv : (τ⁻¹ * Fin.revPerm)⁻¹ = Fin.revPerm * τ := by
    rw [mul_inv_rev, inv_inv]
    congr 1
  have h₃ : permutationInversionCount L (τ⁻¹ * Fin.revPerm) =
      permutationInversionCount L (Fin.revPerm * τ) := by
    rw [← permutationInversionCount_inv (τ⁻¹ * Fin.revPerm), hinv]
  rw [mul_inv_cancel_left, h₃]
  rw [mul_one, permutationInversionCount_one, add_zero] at h₁
  omega

end Inversions

section Factor

variable {G : Type*} [Group G] {U V W X : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ G U} {υ : Representation ℂ G V}
  {γ : Representation ℂ G W} {χ : Representation ℂ G X}

/-- If `e ∘ d = E ∘ M` with `d` onto and `e`, `E` injective, then `M` factors through `d` by an
injective intertwining map. -/
theorem exists_injective_factor_of_comp_eq (d : ρ.IntertwiningMap υ) (e : υ.IntertwiningMap χ)
    (E : γ.IntertwiningMap χ) (M : ρ.IntertwiningMap γ) (hd : Function.Surjective d)
    (he : Function.Injective e) (hE : Function.Injective E) (h : e.comp d = E.comp M) :
    ∃ f : υ.IntertwiningMap γ, Function.Injective f ∧ f.comp d = M := by
  have key : ∀ a b, d a = d b ↔ M a = M b := by
    intro a b
    have ha : e (d a) = E (M a) := DFunLike.congr_fun h a
    have hb : e (d b) = E (M b) := DFunLike.congr_fun h b
    constructor
    · intro hab
      apply hE
      rw [← ha, ← hb, hab]
    · intro hab
      apply he
      rw [ha, hb, hab]
  let g := Function.surjInv hd
  have hg : ∀ v, d (g v) = v := Function.surjInv_eq hd
  let fl : V →ₗ[ℂ] W :=
    { toFun := fun v => M (g v)
      map_add' := fun v w => by
        rw [← map_add]
        exact (key _ _).mp (by rw [map_add, hg, hg, hg])
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul]
        exact (key _ _).mp (by rw [map_smul, hg, hg]) }
  refine ⟨fl.intertwiningMap_of_isIntertwiningMap υ γ fun x v => ?_, ?_, ?_⟩
  · change M (g (υ x v)) = γ x (M (g v))
    rw [← M.isIntertwining]
    exact (key _ _).mp (by rw [d.isIntertwining, hg, hg])
  · intro v w hvw
    have hM : M (g v) = M (g w) := hvw
    rw [← hg v, ← hg w]
    exact (key _ _).mpr hM
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change M (g (d a)) = M a
    exact (key _ _).mp (hg _)

end Factor

section CompositionImage

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B C : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ σ' : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 1000000 in
/-- Suppose the cleared cocycle relation holds for `σ` and `σ'`, and the value at `σ s` of a
normalized presentation of `σ'` is an injection `E` after a map `D` out of `I(σπ, σs)`. Then
every representation isomorphic to the image of a normalized value of `σ' σ` at `s` embeds into
the target of `D`. -/
theorem exists_injective_of_isNormalizedValue_comp
    (hcoc : CocycleAt (ν := ν) σ σ' π)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hs₁ : P₁.IsRegularAt s)
    (hsQ : Q.IsRegularAt (permutedParameter σ s))
    {A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (σ' * σ) π)
      (permutedParameter (σ' * σ) s)}
    (hA : IsNormalizedValue F ψ ν (σ' * σ) π s A)
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    (φ : letI := F.canonicalTopologicalData.topology
      A.range.toRepresentation.Equiv V.representation)
    {J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C} {t : Fin C.length → ℂ}
    (D : InducedMap F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ s) J t)
    (E : InducedMap F.canonicalTopologicalData C J t
      (B' := permutedShape (permutedShape B σ) σ')
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ' (permutedParameter σ s)))
    (hE : Function.Injective E) (hDE : E.comp D = Q.value (permutedParameter σ s)) :
    ∃ f : (letI := F.canonicalTopologicalData.topology
        V.representation.IntertwiningMap (induced F.canonicalTopologicalData C J t).representation),
      Function.Injective f := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨d, e, hd, he, hed⟩ := exists_imageFactorization A φ
  have hAP := IsNormalizedValue.eq_comp_of_cocycleAt hcoc hP₁ hQ hs₁ hsQ hA
  obtain ⟨f, hf, -⟩ := exists_injective_factor_of_comp_eq d e E (D.comp (P₁.value s)) hd he hE
    (by rw [hed, hAP, ← hDE]; rfl)
  exact ⟨f, hf⟩

end CompositionImage

section SegmentFactorization

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- At a point `u` where the simultaneous normalized reversal of the segments is regular, with
the separate normalized reversals regular at the offsets `a`, its value is an injection after a
map into `I(J, t)`, the `J_i` being isomorphic to the images of the separate reversals. -/
theorem exists_segmentReversal_value_factorization
    (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (u : Fin (segmentShape n k).length → ℂ) (hu : u = segmentParametersWithOffsets k a t)
    (P : SegmentReversalPresentation.{uF, uV} k n π)
    (hP : IsNormalizedPresentation.{uF, uV} F ψ ν (B := segmentShape n k) (segmentReversal k)
      (segmentBlocks.{uF, max uF uV} F.canonicalTopologicalData (n := n) k π) P)
    (hreg : P.IsRegularAt u)
    (Q : SegmentLocalReversalPresentations.{uF, uV} k n π)
    (hQ : ∀ i : Fin m, IsNormalizedPresentation.{uF, uV} F ψ ν (B := segmentRefinement n k i)
      Fin.revPerm (segmentLocalBlocks.{uF, uV} F.canonicalTopologicalData n k π i) (Q i))
    (hQreg : ∀ i, (Q i).IsRegularAt (a i))
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i : Fin m, letI := F.canonicalTopologicalData.topology
      Nonempty (((Q i).value (a i)).range.toRepresentation.Equiv (J i).representation)) :
    ∃ (D : InducedMap F.canonicalTopologicalData (segmentShape n k)
        (segmentBlocks.{uF, max uF uV} F.canonicalTopologicalData (n := n) k π) u J t)
      (E : InducedMap F.canonicalTopologicalData (segmentBlockShape n k) J t
        (B' := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (T := F.canonicalTopologicalData) (B := segmentShape n k) (segmentReversal k)
          (segmentBlocks.{uF, max uF uV} F.canonicalTopologicalData (n := n) k π))
        (permutedParameter (B := segmentShape n k) (segmentReversal k) u)),
      Function.Injective E ∧ E.comp D = P.value u := by
  subst hu
  obtain ⟨D, E, d, e, -, hE, -, -, hDE⟩ := exists_segmentReversal_factorization.{uF, uV}
    F.canonicalTopologicalData n k π a (fun i => (Q i).value (a i)) J hJ
  exact ⟨D t, E t, hE t,
    ((segmentReversal_value_eq.{uF, uV} ψ ν n k π t hπ P Q hP hQ a hreg hQreg).trans (hDE t)).symm⟩

end SegmentFactorization

section SegmentWorld

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  (n₀ k₁ k₂ : ℕ)

local notation "T" => F.canonicalTopologicalData
local notation "nn" => (fun _ : Fin 2 => n₀)
local notation "kk" => ![k₁, k₂]

/-- The offsets `k_i / 2 - j` of the blocks of the two Speh segments. -/
abbrev spehSplitOffsets : ∀ i : Fin 2, Fin (![k₁, k₂] i + 1) → ℂ :=
  fun i j => ((((![k₁, k₂] i : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)

/-- The shifts `-(k₂ + 1)/2` and `(k₁ + 1)/2` of the two pieces. -/
abbrev spehSplitShift : Fin 2 → ℂ :=
  ![((-(((k₂ : ℝ) + 1) / 2) : ℝ) : ℂ), ((((k₁ : ℝ) + 1) / 2 : ℝ) : ℂ)]

/-- Reversing all blocks after reversing each segment puts the two segments in place:
`σ = w_s⁻¹ w₀` carries `k/2 - j` (`k = k₁ + k₂ + 1`) to the segment offsets plus the shifts. -/
theorem permutedParameter_spehSplit :
    permutedParameter (B := segmentShape nn kk)
        ((segmentReversal kk)⁻¹ * Fin.revPerm : Equiv.Perm (Fin (∑ i, (kk i + 1))))
        (fun j => ((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) =
      segmentParametersWithOffsets kk (spehSplitOffsets k₁ k₂) (spehSplitShift k₁ k₂) := by
  funext q
  obtain ⟨⟨i, j⟩, rfl⟩ := (segmentPosition kk).surjective q
  change ((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 -
      ((((segmentReversal kk)⁻¹ * Fin.revPerm : Equiv.Perm (Fin (∑ i, (kk i + 1))))⁻¹
        (segmentPosition kk ⟨i, j⟩) : Fin _) : ℕ) : ℝ) : ℂ) =
    spehSplitOffsets k₁ k₂ ((segmentPosition kk).symm (segmentPosition kk ⟨i, j⟩)).1
        ((segmentPosition kk).symm (segmentPosition kk ⟨i, j⟩)).2 +
      spehSplitShift k₁ k₂ ((segmentPosition kk).symm (segmentPosition kk ⟨i, j⟩)).1
  rw [Equiv.symm_apply_apply, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
    segmentReversal_position, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply,
    Fin.val_rev]
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) i
  · intro j
    have h : ∑ i, (![k₁, k₂] i + 1) - (((segmentPosition ![k₁, k₂] ⟨0, j.rev⟩ : Fin _) : ℕ) + 1) =
        k₂ + 1 + j := by
      have hS : ∑ i, (![k₁, k₂] i + 1) = k₁ + 1 + (k₂ + 1) := by simp [Fin.sum_univ_two]
      have hp : ((segmentPosition ![k₁, k₂] ⟨0, j.rev⟩ : Fin _) : ℕ) = j.rev := by
        simp [segmentPosition]
      have hr : ((j.rev : Fin _) : ℕ) + j = k₁ := by
        have hj := j.isLt
        rw [Fin.val_rev]
        simp only [Matrix.cons_val_zero] at hj ⊢
        omega
      omega
    rw [h]
    simp only [spehSplitOffsets, spehSplitShift, Matrix.cons_val_zero]
    push_cast
    ring
  · intro j
    have h : ∑ i, (![k₁, k₂] i + 1) -
        (((segmentPosition ![k₁, k₂] ⟨Fin.succ 0, j.rev⟩ : Fin _) : ℕ) + 1) = j := by
      have hS : ∑ i, (![k₁, k₂] i + 1) = k₁ + 1 + (k₂ + 1) := by simp [Fin.sum_univ_two]
      have hp : ((segmentPosition ![k₁, k₂] ⟨Fin.succ 0, j.rev⟩ : Fin _) : ℕ) =
          k₁ + 1 + j.rev := by
        simp [segmentPosition]
      have hr : ((j.rev : Fin _) : ℕ) + j = k₂ := by
        have hj := j.isLt
        rw [Fin.val_rev]
        simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hj ⊢
        omega
      omega
    rw [h]
    simp only [spehSplitOffsets, spehSplitShift, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    push_cast
    ring

/-- `σ = w_s⁻¹ w₀`: reverse all blocks, then each segment back. -/
abbrev spehSplitPerm : Equiv.Perm (Fin (∑ i, (![k₁, k₂] i + 1))) :=
  (segmentReversal ![k₁, k₂])⁻¹ * Fin.revPerm

/-- A parameter `c - j` decreasing along the blocks is strictly dominant for every
permutation. -/
theorem re_sub_pos_of_mem_permutationInversions {L : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin L)) :
    ∀ ij ∈ permutationInversions L σ,
      0 < ((((c - (ij.1 : ℕ) : ℝ) : ℂ)) - (((c - (ij.2 : ℕ) : ℝ) : ℂ))).re := by
  intro ij hij
  have hlt : ij.1 < ij.2 := ((mem_permutationInversions_iff _ _ _).mp hij).1
  have hlt' : ((ij.1 : ℕ) : ℝ) < ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

/-- The segment offsets plus the shifts are strictly dominant for the reversal of each
segment. -/
theorem segmentReversal_strict_spehSplit :
    ∀ ij ∈ permutationInversions (∑ i, (![k₁, k₂] i + 1)) (segmentReversal ![k₁, k₂]),
      0 < (segmentParametersWithOffsets ![k₁, k₂] (spehSplitOffsets k₁ k₂)
          (spehSplitShift k₁ k₂) ij.1 -
        segmentParametersWithOffsets ![k₁, k₂] (spehSplitOffsets k₁ k₂)
          (spehSplitShift k₁ k₂) ij.2).re := by
  rintro ⟨q, q'⟩ hq
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition ![k₁, k₂]).surjective q
  obtain ⟨⟨i', b⟩, rfl⟩ := (segmentPosition ![k₁, k₂]).surjective q'
  obtain ⟨rfl, hab⟩ := (mem_segmentReversal_inversions_positions ![k₁, k₂] i i' a b).mp hq
  simp only [segmentParametersWithOffsets]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hab' : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  linarith

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- MW §I.6.3, printed p. 623, in the segment picture: an image `V` of `N(w₀, δ[k/2] ⊗ ⋯ ⊗
δ[-k/2], 0)`, `k = k₁ + k₂ + 1`, embeds into `I((J₁, J₂), (-(k₂ + 1)/2, (k₁ + 1)/2))` with
`J₁`, `J₂` Speh blocks for `(δ, k₁)` and `(δ, k₂)`. -/
theorem exists_spehSegment_embedding
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n₀ + 1) F.Carrier))
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (∑ i, (kk i + 1) * (nn i + 1)) F.Carrier))
    (hV : ∃ A, IsNormalizedValue F ψ ν (B := segmentShape nn kk)
        (segmentReversal kk * spehSplitPerm k₁ k₂ : Equiv.Perm (Fin (∑ i, (kk i + 1))))
        (segmentBlocks T (n := nn) kk (fun _ => δ))
        (fun j => ((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv V.representation)) :
    ∃ J : Blocks.{uF, max uF uV} T (segmentBlockShape nn kk),
      (∀ i, IsSpehBlock F ψ ν (Nat.succ_pos n₀) δ (kk i) (J i)) ∧
      ∃ f : (letI := F.canonicalTopologicalData.topology; V.representation.IntertwiningMap
          (induced T (segmentBlockShape nn kk) J (spehSplitShift k₁ k₂)).representation),
        Function.Injective f := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨A, hA, ⟨φ⟩⟩ := hV
  have hadm : δ.IsAdmissible :=
    Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F T δ.representation
      δ.isSmooth hδ.1
  have htemp : Representation.IsIrreducible δ.representation ∧ δ.IsAdmissible ∧
      F.canonicalTopologicalData.IsTempered δ.representation :=
    ⟨hδ.1, hadm, Unramified.isTempered_of_isSquareIntegrable F T hδ.2.2⟩
  let lam : Fin (segmentShape nn kk).length → ℂ :=
    fun j => ((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)
  obtain ⟨P₁, hP₁, hreg₁⟩ := (temperedStrictHolomorphy p F ψ ν _ (segmentShape nn kk)
    (segmentBlocks T (n := nn) kk (fun _ => δ)) (fun _ => htemp) (spehSplitPerm k₁ k₂) lam
    (re_sub_pos_of_mem_permutationInversions _ _)).1
  obtain ⟨Q₂, hQ₂, hreg₂⟩ := (temperedStrictHolomorphy p F ψ ν _
    (permutedShape (segmentShape nn kk) (spehSplitPerm k₁ k₂))
    (permutedBlocks (B := segmentShape nn kk) (spehSplitPerm k₁ k₂)
      (segmentBlocks T (n := nn) kk (fun _ => δ)))
    (fun _ => htemp) (segmentReversal kk)
    (permutedParameter (B := segmentShape nn kk) (spehSplitPerm k₁ k₂) lam)
    (by rw [permutedParameter_spehSplit]; exact segmentReversal_strict_spehSplit k₁ k₂)).1
  have hlen : permutationInversionCount (segmentShape nn kk).length
      (segmentReversal kk * spehSplitPerm k₁ k₂) =
      permutationInversionCount (segmentShape nn kk).length (segmentReversal kk) +
        permutationInversionCount (segmentShape nn kk).length (spehSplitPerm k₁ k₂) :=
    permutationInversionCount_revPerm_split (segmentReversal kk)
  have hcoc : CocycleAt (ν := ν) (B := segmentShape nn kk) (spehSplitPerm k₁ k₂)
      (segmentReversal kk) (segmentBlocks T (n := nn) kk (fun _ => δ)) :=
    cocycleAt_of_length_additive (B := segmentShape nn kk) integralCocycle.{uF, uV}
      (fun _ => ⟨hδ.1, hadm⟩) hlen
  have c2 : Q₂.IsRegularAt (permutedParameter (B := segmentShape nn kk) (spehSplitPerm k₁ k₂) lam) :=
    hreg₂
  have hloc : ∀ i : Fin 2, IsNormalizedHolomorphicAt F ψ ν (B := segmentRefinement nn kk i)
      Fin.revPerm (segmentLocalBlocks T nn kk (fun _ => δ) i) (spehSplitOffsets k₁ k₂ i) :=
    fun i => (temperedStrictHolomorphy p F ψ ν _ (segmentRefinement nn kk i)
      (segmentLocalBlocks T nn kk (fun _ => δ) i) (fun _ => htemp) Fin.revPerm
      (spehSplitOffsets k₁ k₂ i) (re_sub_pos_of_mem_permutationInversions _ _)).1
  unfold IsNormalizedHolomorphicAt IsHolomorphicAt at hloc
  choose Q hQ hQreg using hloc
  let J : Blocks.{uF, max uF uV} T (segmentBlockShape nn kk) := fun i =>
    SmoothRep.subrepresentation _ ((Q i).value (spehSplitOffsets k₁ k₂ i)).range
  have hJa (i : Fin 2) : IsNormalizedValue F ψ ν
      (B := BlockShape.uniform (kk i + 1) (n₀ + 1) (Nat.succ_pos n₀))
      Fin.revPerm (fun _ => δ) (fun j => ((((kk i : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ))
      ((Q i).value (spehSplitOffsets k₁ k₂ i)) :=
    ⟨Q i, hQ i, hQreg i, rfl⟩
  have hJb (i : Fin 2) : Nonempty (((Q i).value (spehSplitOffsets k₁ k₂ i)).range.toRepresentation.Equiv
      (J i).representation) := ⟨Representation.Equiv.refl _⟩
  have hJ (i : Fin 2) : IsSpehBlock F ψ ν (Nat.succ_pos n₀) δ (kk i) (J i) :=
    ⟨_, hJa i, hJb i⟩
  obtain ⟨D, E, hE, hDE⟩ := exists_segmentReversal_value_factorization ψ ν nn kk (fun _ => δ)
    (fun _ => hadm) (spehSplitOffsets k₁ k₂) (spehSplitShift k₁ k₂)
    (permutedParameter (B := segmentShape nn kk) (spehSplitPerm k₁ k₂) lam)
    (permutedParameter_spehSplit n₀ k₁ k₂)
    Q₂ hQ₂ hreg₂ Q hQ hQreg J hJb
  exact ⟨J, hJ, exists_injective_of_isNormalizedValue_comp (B := segmentShape nn kk) hcoc
    hP₁ hQ₂ (s := lam) hreg₁ c2 hA φ D E hE hDE⟩

end SegmentWorld

end Langlands.NormalizedIntertwining
