import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular

/-!
# Presentations of the reversal inside segments

The induced family presents the unnormalized or normalized reversal inside segments, given the
corresponding segment presentations and a nonzero product denominator at some parameter. For
the centred choice and normalized segment presentations regular at their base points, the
module `SegmentHolomorphy` proves holomorphy of the restriction along `t ↦ λ(t)`. See the
paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

/-! ### Changing the target of a family -/

section Cast

variable {N : ℕ} {ι : Type} [Fintype ι] {B B₁ B₂ : BlockShape N} {π : Blocks F B}
  {π₁ : Blocks F B₁} {π₂ : Blocks F B₂} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ} {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ}

/-- A family transported to an equal target shape, with equal blocks and parameters. -/
def castTargetFamily (P : MeromorphicFamily π π₁ θ θ₁) (hB : B₁ = B₂)
    (hπ : HEq π₁ π₂) (hθ : HEq θ₁ θ₂) : MeromorphicFamily π π₂ θ θ₂ := by
  subst hB
  cases hπ
  cases hθ
  exact P

theorem castTargetFamily_den (P : MeromorphicFamily π π₁ θ θ₁) (hB : B₁ = B₂)
    (hπ : HEq π₁ π₂) (hθ : HEq θ₁ θ₂) : (castTargetFamily P hB hπ hθ).den = P.den := by
  subst hB
  cases hπ
  cases hθ
  rfl

theorem castTargetFamily_num_apply (P : MeromorphicFamily π π₁ θ θ₁) (hB : B₁ = B₂)
    (hπ : HEq π₁ π₂) (hθ : HEq θ₁ θ₂) (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
    (((castTargetFamily P hB hπ hθ).num t).1 f : Langlands.GeneralLinear N F → ℂ) =
      ((P.num t).1 f : Langlands.GeneralLinear N F → ℂ) := by
  subst hB
  cases hπ
  cases hθ
  rfl

theorem castTargetFamily_value_apply (P : MeromorphicFamily π π₁ θ θ₁)
    (hB : B₁ = B₂) (hπ : HEq π₁ π₂) (hθ : HEq θ₁ θ₂) (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
    (((castTargetFamily P hB hπ hθ).value t).1 f : Langlands.GeneralLinear N F → ℂ) =
      ((P.value t).1 f : Langlands.GeneralLinear N F → ℂ) := by
  subst hB
  cases hπ
  cases hθ
  rfl

end Cast

/-! ### Scalar multiples of tensor products -/

open StageTensor in
theorem tensorMap_smul_congr {c : ℕ} {α : Fin c → Type} {Z : ∀ j, Submodule ℂ (α j → ℂ)}
    {T T' : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)} (a : Fin c → ℂ)
    (h : ∀ j, ∀ v ∈ Z j, T' j v = a j • T j v) {φ : (∀ j, α j) → ℂ}
    (hφ : φ ∈ RealLeviProducts.prodSpan Z) :
    tensorMap T' φ = (∏ j, a j) • tensorMap T φ := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    rw [tensorMap_prod, tensorMap_prod]
    funext κ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h j (v j) (hv j)]
    rfl
  | hzero => simp
  | hadd φ ψ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
  | hsmul b φ _ h₁ => rw [map_smul, map_smul, h₁, smul_comm]

/-! ### The reversed target -/

section Segment

variable {m : ℕ} {n k : Fin m → ℕ}

variable (n k) in
/-- The reversed refinement flattens to the permuted segment shape. -/
theorem flatten_segRef' :
    (segmentBlockShape n k).flatten (segRef' n k) =
      permutedShape (segmentShape n k) (segmentReversal k) := by
  refine BlockShape.ext_of_size rfl fun j => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
  change n ((segmentPosition k).symm (segmentPosition k ⟨i, a⟩)).1 + 1 =
    n ((segmentPosition k).symm ((segmentReversal k).symm (segmentPosition k ⟨i, a⟩))).1 + 1
  rw [segmentReversal_symm, segmentReversal_position, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

theorem segInner'_heq (π : ∀ i, Block F (n i + 1)) :
    HEq (flattenBlocks (segRef' n k) (segInner' n k π))
      (permutedBlocks (B := segmentShape n k) (segmentReversal k) (segmentBlocks k π)) := by
  refine Function.hfunext rfl fun a a' haa => ?_
  obtain rfl := eq_of_heq haa
  obtain ⟨⟨i, b⟩, rfl⟩ := (segmentPosition k).surjective a
  have hi : ((segmentPosition k).symm ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, b⟩))).1 =
      ((segmentPosition k).symm (segmentPosition k ⟨i, b⟩)).1 := by
    change ((segmentPosition k).symm ((segmentReversal k).symm (segmentPosition k ⟨i, b⟩))).1 = _
    rw [segmentReversal_symm, segmentReversal_position, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  change HEq (π ((segmentPosition k).symm (segmentPosition k ⟨i, b⟩)).1)
    (π ((segmentPosition k).symm ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, b⟩))).1)
  rw [hi]

theorem segRevParam_heq :
    HEq (segRevParam (k := k))
      (permutedParameter (B := segmentShape n k) (segmentReversal k)) :=
  HEq.rfl

end Segment

/-! ### Values of the induced family -/

theorem meromorphicFamily_value_apply {N : ℕ} {ι : Type} [Fintype ι] {B B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ)
    (f : inducedKFinite π (θ t)) :
    ((P.value t).1 f : Langlands.GeneralLinear N F → ℂ) =
      (P.den t)⁻¹ • ((P.num t).1 f : Langlands.GeneralLinear N F → ℂ) :=
  rfl

theorem stageMap_smul_left {N : ℕ} {C : BlockShape N} (z : Fin C.length → ℂ) (a : ℂ)
    (L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)) :
    stageMap C z (a • L) = a • stageMap C z L := by
  ext f g
  simp only [stageMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

section SegValue

variable {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}

open StageTensor in
/-- The values of the induced family are the induced maps of the values of the segments. -/
theorem segFamily_value_apply
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (hne : ∃ s, ∀ i, (P i).den (segU (n := n) c s i) ≠ 0)
    (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    (((segFamily P c hne).value s).1 f : Langlands.GeneralLinear _ F → ℂ) =
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (tensorMap fun i => inducedMapExtend ((P i).value (segU (n := n) c s i))) f := by
  rw [meromorphicFamily_value_apply (segFamily P c hne) s f, segFamily_num_apply, segFamily_den]
  have h : stageMap (segmentBlockShape n k) (segZ (n := n) c s)
      (tensorMap fun i => inducedMapExtend ((P i).value (segU (n := n) c s i))) f =
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        ((∏ i, ((P i).den (segU (n := n) c s i))⁻¹) •
          tensorMap (segT (fun i => (P i).num) c s)) f := by
    refine stageMap_congr fun κ hκ => ?_
    rw [LinearMap.smul_apply]
    refine tensorMap_smul_congr (fun i => ((P i).den (segU (n := n) c s i))⁻¹)
      (fun i v hv => ?_) (slice_mem_prodSpan_of_flatten _ f.2 hκ)
    rw [inducedMapExtend_apply _ hv]
    change _ = _ • inducedMapExtend ((P i).num (segU (n := n) c s i)) v
    rw [inducedMapExtend_apply _ hv]
    rfl
  rw [h, stageMap_smul_left, Finset.prod_inv_distrib]
  rfl

end SegValue

/-! ### The unnormalized operator -/

section Unnormalized

variable {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}

/-- **The induced family presents the unnormalized operator.** For unnormalized presentations
of the reversals of the segments, the induced family, transported to the permuted target, is an
unnormalized presentation of the reversal inside segments. -/
theorem segFamily_isUnnormalized [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (P0 : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hP0 : ∀ i, IsUnnormalizedPresentation μ Fin.revPerm (segInner n k π i) (P0 i))
    (c : Fin m → ℂ) (hne : ∃ s, ∀ i, (P0 i).den (segU (n := n) c s i) ≠ 0) :
    IsUnnormalizedPresentation μ (B := segmentShape n k) (segmentReversal k) (segmentBlocks k π)
      (castTargetFamily (segFamily P0 c hne) (flatten_segRef' n k) (segInner'_heq π)
        segRevParam_heq) := by
  choose C0 hC0 using hP0
  refine ⟨∑ i, |C0 i|, fun s hs => ?_⟩
  have hu : ∀ i, ∀ ij ∈ permutationInversions (k i + 1)
      (Fin.revPerm : Equiv.Perm (Fin (k i + 1))),
      C0 i < (segU (n := n) c s i ij.1 - segU (n := n) c s i ij.2).re := by
    intro i ij hij
    have hab : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    have hmem := (mem_segmentReversal_inversions_positions k i i ij.1 ij.2).mpr ⟨rfl, hab⟩
    have h1 := hs _ hmem
    have h2 : segU (n := n) c s i ij.1 - segU (n := n) c s i ij.2 =
        s (segmentPosition k ⟨i, ij.1⟩) - s (segmentPosition k ⟨i, ij.2⟩) := by
      change (s (segmentPosition k ⟨i, ij.1⟩) - segZ (n := n) c s i) -
        (s (segmentPosition k ⟨i, ij.2⟩) - segZ (n := n) c s i) = _
      ring
    rw [h2]
    calc C0 i ≤ |C0 i| := le_abs_self _
      _ ≤ ∑ j, |C0 j| := Finset.single_le_sum (fun j _ => abs_nonneg (C0 j)) (Finset.mem_univ i)
      _ < _ := h1
  refine ⟨?_, fun f g => ?_⟩
  · change (castTargetFamily (segFamily P0 c hne) (flatten_segRef' n k) (segInner'_heq π)
      segRevParam_heq).den s ≠ 0
    rw [castTargetFamily_den, segFamily_den]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hC0 i _ (hu i)).1
  · have hint := segIntegral μ c s (fun i => (P0 i).value (segU (n := n) c s i))
      (fun i => (hC0 i _ (hu i)).2) f.2 g
    refine ⟨hint.1, hint.2.trans ?_⟩
    exact (congrFun ((castTargetFamily_value_apply (segFamily P0 c hne) (flatten_segRef' n k)
      (segInner'_heq π) segRevParam_heq s f).trans
      (segFamily_value_apply P0 c hne s f)) g).symm

end Unnormalized

/-! ### The normalized operator -/

section Normalized

variable {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}

/-- A point whose inner parameters lie in the convergence cones of all segments. -/
theorem exists_segU_cone (c : Fin m → ℂ) (C : Fin m → ℝ) :
    ∃ s : Fin (∑ i, (k i + 1)) → ℂ, ∀ i, ∀ ij ∈ permutationInversions (k i + 1)
      (Fin.revPerm : Equiv.Perm (Fin (k i + 1))),
      C i < (segU (n := n) c s i ij.1 - segU (n := n) c s i ij.2).re := by
  let D : ℝ := ∑ i, |C i| + 1
  let s : Fin (∑ i, (k i + 1)) → ℂ := fun j =>
    -((fun p : Σ i, Fin (k i + 1) => ((p.2 : ℕ) : ℂ)) ((segmentPosition k).symm j)) * (D : ℂ)
  refine ⟨s, fun i ij hij => ?_⟩
  have hab : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
  have h2 : segU (n := n) c s i ij.1 - segU (n := n) c s i ij.2 =
      (((ij.2 : ℕ) : ℂ) - ((ij.1 : ℕ) : ℂ)) * (D : ℂ) := by
    have hs : ∀ a : Fin (k i + 1), s (segmentPosition k ⟨i, a⟩) = -((a : ℕ) : ℂ) * (D : ℂ) := by
      intro a
      show -((fun p : Σ i, Fin (k i + 1) => ((p.2 : ℕ) : ℂ))
        ((segmentPosition k).symm (segmentPosition k ⟨i, a⟩))) * (D : ℂ) = _
      rw [Equiv.symm_apply_apply]
    change (s (segmentPosition k ⟨i, ij.1⟩) - segZ (n := n) c s i) -
      (s (segmentPosition k ⟨i, ij.2⟩) - segZ (n := n) c s i) = _
    rw [hs, hs]
    ring
  rw [h2]
  have hre : ((((ij.2 : ℕ) : ℂ) - ((ij.1 : ℕ) : ℂ)) * (D : ℂ)).re =
      (((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ)) * D := by
    simp [Complex.mul_re]
  rw [hre]
  have h1 : ((ij.1 : ℕ) : ℝ) + 1 ≤ ((ij.2 : ℕ) : ℝ) := by
    have : (ij.1 : ℕ) + 1 ≤ (ij.2 : ℕ) := hab
    exact_mod_cast this
  have hC : C i < D := by
    have := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    simp only [D]
    linarith
  have hD : 0 < D := by
    have : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun j _ => abs_nonneg (C j)
    simp only [D]
    linarith
  nlinarith

variable [MeasurableSpace F] (S : ParameterSystem F)

/-- The Langlands parameters of the blocks of the segment shape. -/
def segDs (ds : ∀ i, Fin (k i + 1) → List S.Param) :
    Fin (∑ i, (k i + 1)) → List S.Param :=
  fun j => (fun p : Σ i, Fin (k i + 1) => ds p.1 p.2) ((segmentPosition k).symm j)

theorem segDs_position (ds : ∀ i, Fin (k i + 1) → List S.Param) (i : Fin m)
    (a : Fin (k i + 1)) : segDs S ds (segmentPosition k ⟨i, a⟩) = ds i a := by
  show (fun p : Σ i, Fin (k i + 1) => ds p.1 p.2)
    ((segmentPosition k).symm (segmentPosition k ⟨i, a⟩)) = ds i a
  rw [Equiv.symm_apply_apply]

theorem normalizingNumerator_seg (ds : ∀ i, Fin (k i + 1) → List S.Param) (c : Fin m → ℂ)
    (s : Fin (∑ i, (k i + 1)) → ℂ) :
    normalizingNumerator S (segmentReversal k) (segDs S ds) s =
      ∏ i, normalizingNumerator S Fin.revPerm (ds i) (segU (n := n) c s i) := by
  unfold normalizingNumerator
  rw [prod_segmentReversal_inversions]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ab _ => ?_
  rw [segDs_position, segDs_position]
  congr 1
  change _ = 1 + (s (segmentPosition k ⟨i, ab.1⟩) - segZ (n := n) c s i) -
    (s (segmentPosition k ⟨i, ab.2⟩) - segZ (n := n) c s i)
  ring

theorem normalizingDenominator_seg (ds : ∀ i, Fin (k i + 1) → List S.Param) (a : Fˣ)
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) :
    normalizingDenominator S (segmentReversal k) (segDs S ds) a s =
      ∏ i, normalizingDenominator S Fin.revPerm (ds i) a (segU (n := n) c s i) := by
  unfold normalizingDenominator
  rw [prod_segmentReversal_inversions]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun ab _ => ?_
  rw [segDs_position, segDs_position]
  have h : s (segmentPosition k ⟨i, ab.1⟩) - s (segmentPosition k ⟨i, ab.2⟩) =
      segU (n := n) c s i ab.1 - segU (n := n) c s i ab.2 := by
    change _ = (s (segmentPosition k ⟨i, ab.1⟩) - segZ (n := n) c s i) -
      (s (segmentPosition k ⟨i, ab.2⟩) - segZ (n := n) c s i)
    ring
  rw [h]

omit [MeasurableSpace F] in
open StageTensor in
/-- Scalar relations between the segment numerators give the relation on tensor products. -/
theorem seg_tensor_key
    (P P0 : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (A Bc : Fin m → ℂ) (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (h : ∀ i, A i • (P i).num (segU (n := n) c s i) = Bc i • (P0 i).num (segU (n := n) c s i))
    (φ : ((i : Fin (segmentBlockShape n k).length) →
      Langlands.GeneralLinear ((segmentBlockShape n k).size i) F) → ℂ)
    (hφ : φ ∈ RealLeviProducts.prodSpan fun i =>
      inducedKFinite (segInner n k π i) (segU (n := n) c s i)) :
    (∏ i, A i) • tensorMap (segT (fun i => (P i).num) c s) φ =
      (∏ i, Bc i) • tensorMap (segT (fun i => (P0 i).num) c s) φ := by
  have h1 := tensorMap_smul_congr A (T := segT (fun i => (P i).num) c s)
    (T' := fun i => A i • segT (fun i => (P i).num) c s i) (fun i v hv => rfl) hφ
  have h2 := tensorMap_smul_congr Bc (T := segT (fun i => (P0 i).num) c s)
    (T' := fun i => Bc i • segT (fun i => (P0 i).num) c s i) (fun i v hv => rfl) hφ
  refine h1.symm.trans (Eq.trans ?_ h2)
  refine tensorMap_congr (fun i v hv => ?_) hφ
  have e1 : segT (fun i => (P i).num) c s i v =
      Subtype.val (((P i).num (segU (n := n) c s i)).1 ⟨v, hv⟩) :=
    inducedMapExtend_apply _ hv
  have e2 : segT (fun i => (P0 i).num) c s i v =
      Subtype.val (((P0 i).num (segU (n := n) c s i)).1 ⟨v, hv⟩) :=
    inducedMapExtend_apply _ hv
  have e3 := congrArg (fun T : InducedMap _ _ _ _ => Subtype.val (T.1 ⟨v, hv⟩)) (h i)
  calc (A i • segT (fun i => (P i).num) c s i) v
      = A i • segT (fun i => (P i).num) c s i v := rfl
    _ = A i • Subtype.val (((P i).num (segU (n := n) c s i)).1 ⟨v, hv⟩) := by rw [e1]
    _ = Bc i • Subtype.val (((P0 i).num (segU (n := n) c s i)).1 ⟨v, hv⟩) := e3
    _ = Bc i • segT (fun i => (P0 i).num) c s i v := by rw [e2]
    _ = (Bc i • segT (fun i => (P0 i).num) c s i) v := rfl

omit [MeasurableSpace F] in
open StageTensor in
/-- Scalar relations between the segment numerators induce the same relation between the induced
numerators, with the products of the scalars. -/
theorem seg_tensor_relation
    (P P0 : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (A Bc : Fin m → ℂ) (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (h : ∀ i, A i • (P i).num (segU (n := n) c s i) = Bc i • (P0 i).num (segU (n := n) c s i))
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    (∏ i, A i) • stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (tensorMap (segT (fun i => (P i).num) c s)) f =
      (∏ i, Bc i) • stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (tensorMap (segT (fun i => (P0 i).num) c s)) f := by
  have e := stageMap_congr (C := segmentBlockShape n k) (z := segZ (n := n) c s)
    (L₁ := (∏ i, A i) • tensorMap (segT (fun i => (P i).num) c s))
    (L₂ := (∏ i, Bc i) • tensorMap (segT (fun i => (P0 i).num) c s)) (f := f.1)
    (fun κ hκ => by
      have hZ := slice_mem_prodSpan_of_flatten (D := segRef n k) (π := segInner n k π)
        (segZ (n := n) (k := k) c s) f.2 hκ
      exact seg_tensor_key P P0 A Bc c s h _ hZ)
  rw [stageMap_smul_left, stageMap_smul_left] at e
  exact e

open StageTensor in
/-- The cleared relation between the induced normalized and unnormalized numerators. -/
theorem seg_relation (a : Fˣ)
    (P P0 : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (ds : ∀ i, Fin (k i + 1) → List S.Param)
    (hrel : ∀ i, ∀ u, (normalizingNumerator S Fin.revPerm (ds i) u * (P0 i).den u) • (P i).num u =
      ((P i).den u * normalizingDenominator S Fin.revPerm (ds i) a u) • (P0 i).num u)
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    (∏ i, (normalizingNumerator S Fin.revPerm (ds i) (segU (n := n) c s i) *
        (P0 i).den (segU (n := n) c s i))) •
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (tensorMap (segT (fun i => (P i).num) c s)) f =
    (∏ i, ((P i).den (segU (n := n) c s i) *
        normalizingDenominator S Fin.revPerm (ds i) a (segU (n := n) c s i))) •
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (tensorMap (segT (fun i => (P0 i).num) c s)) f :=
  seg_tensor_relation P P0 _ _ c s (fun i => hrel i _) f

/-- **The induced family presents the normalized operator.** -/
theorem segFamily_isNormalized (a : Fˣ)
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hP : ∀ i, IsNormalizedPresentation S a Fin.revPerm (segInner n k π i) (P i))
    (c : Fin m → ℂ) (hne : ∃ s, ∀ i, (P i).den (segU (n := n) c s i) ≠ 0) :
    IsNormalizedPresentation S a (B := segmentShape n k) (segmentReversal k) (segmentBlocks k π)
      (castTargetFamily (segFamily P c hne) (flatten_segRef' n k) (segInner'_heq π)
        segRevParam_heq) := by
  choose ds P0 hds hP0 hrel using hP
  have hne₀ : ∃ s, ∀ i, (P0 i).den (segU (n := n) c s i) ≠ 0 := by
    choose C0 hC0 using hP0
    obtain ⟨s, hs⟩ := exists_segU_cone (n := n) (k := k) c C0
    exact ⟨s, fun i => (hC0 i _ (hs i)).1⟩
  refine ⟨segDs S ds, castTargetFamily (segFamily P0 c hne₀) (flatten_segRef' n k)
    (segInner'_heq π) segRevParam_heq, fun j => hds _ _,
    segFamily_isUnnormalized (S.selfDualMeasure a) P0 hP0 c hne₀, fun s => ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  have n1 := (castTargetFamily_num_apply (segFamily P c hne) (flatten_segRef' n k)
    (segInner'_heq π) segRevParam_heq s f).trans (segFamily_num_apply P c hne s f)
  have n2 := (castTargetFamily_num_apply (segFamily P0 c hne₀) (flatten_segRef' n k)
    (segInner'_heq π) segRevParam_heq s f).trans (segFamily_num_apply P0 c hne₀ s f)
  have d1 := (congrFun (castTargetFamily_den (segFamily P c hne) (flatten_segRef' n k)
    (segInner'_heq π) segRevParam_heq) s).trans (segFamily_den P c hne s)
  have d2 := (congrFun (castTargetFamily_den (segFamily P0 c hne₀) (flatten_segRef' n k)
    (segInner'_heq π) segRevParam_heq) s).trans (segFamily_den P0 c hne₀ s)
  have hN := normalizingNumerator_seg (n := n) S ds c s
  have hD := normalizingDenominator_seg (n := n) S ds a c s
  have key := seg_relation S a P P0 ds hrel c s f
  have hl : normalizingNumerator S (segmentReversal k) (segDs S ds) s *
      (castTargetFamily (segFamily P0 c hne₀) (flatten_segRef' n k) (segInner'_heq π)
        segRevParam_heq).den s =
      ∏ i, (normalizingNumerator S Fin.revPerm (ds i) (segU (n := n) c s i) *
        (P0 i).den (segU (n := n) c s i)) := by
    rw [hN, d2, Finset.prod_mul_distrib]
    rfl
  have hr : (castTargetFamily (segFamily P c hne) (flatten_segRef' n k) (segInner'_heq π)
        segRevParam_heq).den s * normalizingDenominator S (segmentReversal k) (segDs S ds) a s =
      ∏ i, ((P i).den (segU (n := n) c s i) *
        normalizingDenominator S Fin.revPerm (ds i) a (segU (n := n) c s i)) := by
    rw [hD, d1, Finset.prod_mul_distrib]
    rfl
  have goal' :
      (normalizingNumerator S (segmentReversal k) (segDs S ds) s *
        (castTargetFamily (segFamily P0 c hne₀) (flatten_segRef' n k) (segInner'_heq π)
          segRevParam_heq).den s) •
        Subtype.val (((castTargetFamily (segFamily P c hne) (flatten_segRef' n k)
          (segInner'_heq π) segRevParam_heq).num s).1 f) =
      ((castTargetFamily (segFamily P c hne) (flatten_segRef' n k) (segInner'_heq π)
          segRevParam_heq).den s * normalizingDenominator S (segmentReversal k) (segDs S ds) a s) •
        Subtype.val (((castTargetFamily (segFamily P0 c hne₀) (flatten_segRef' n k)
          (segInner'_heq π) segRevParam_heq).num s).1 f) := by
    rw [hl, hr, n1, n2]
    exact key
  exact goal'

end Normalized

end Langlands.NormalizedIntertwining.Archimedean.Stages
