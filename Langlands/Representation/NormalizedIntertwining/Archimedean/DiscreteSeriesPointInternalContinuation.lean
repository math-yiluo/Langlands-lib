import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation

/-! # Continuation of the internal refinement slice formula -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.HarmonicAnalysis
  LeviTensor MeasureTheory Langlands.Analysis.SeveralComplex
open private differentiable_finset_product tensorOp_comp_scaled
  clear_scalar_denominators from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}
  (σ : ∀ i, Equiv.Perm (Fin (R i).length))

/-- Independent parameters for all the fine blocks of a refinement. -/
abbrev InternalRefinementParameters (R : BlockRefinement B) := (Σ i, Fin (R i).length) → ℂ

/-- Read the parameters of the refinement inside one outer block. -/
abbrev internalInnerParameter (t : InternalRefinementParameters R) (i : Fin B.length) :
    Fin (R i).length → ℂ := fun j => t ⟨i, j⟩

/-- The fine parameters, after adding the common parameter of each outer block. -/
abbrev internalFineParameter (s : Fin B.length → ℂ) (t : InternalRefinementParameters R) :
    Fin (B.flatten R).length → ℂ :=
  complexRefinedParameter B R (internalInnerParameter t) s

private theorem internalFineParameter_position (s : Fin B.length → ℂ)
    (t : InternalRefinementParameters R) (i : Fin B.length) (j : Fin (R i).length) :
    internalFineParameter s t (B.flattenBlockEquiv R ⟨i, j⟩) = s i + t ⟨i, j⟩ := by
  change (let q := (B.flattenBlockEquiv R).symm (B.flattenBlockEquiv R ⟨i, j⟩);
    s q.1 + t q) = _
  rw [Equiv.symm_apply_apply]

/-- A presentation of the fine internal permutation. -/
abbrev InternalRefinementPresentation (δ : ∀ i, Blocks F (R i)) :=
  MeromorphicFamily (flattenedBlocks δ)
    (permutedBlocks (internalRefinementPermutation B R σ) (flattenedBlocks δ)) id
    (permutedParameter (internalRefinementPermutation B R σ))

/-- A presentation of one of the inner permutations. -/
abbrev InternalInnerPresentation (δ : ∀ i, Blocks F (R i)) (i : Fin B.length) :=
  MeromorphicFamily (δ i) (permutedBlocks (σ i) (δ i)) id (permutedParameter (σ i))

/-- Apply an inner numerator after changing the input parameter in the compact picture. -/
def extendInternalInnerNumerator (δ : ∀ i, Blocks F (R i))
    (Q : ∀ i, InternalInnerPresentation σ δ i) (t₀ t : InternalRefinementParameters R)
    (i : Fin B.length) : (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (inducedKFinite (δ i) (internalInnerParameter t₀ i))
    (((inducedKFinite (permutedBlocks (σ i) (δ i))
      (permutedParameter (σ i) (internalInnerParameter t i))).subtype.comp
        ((Q i).num (internalInnerParameter t i)).val).comp
          (changeExponents (R i) (δ i) (internalInnerParameter t₀ i) (internalInnerParameter t i)))

private theorem differentiable_internalInnerNumerator_tensor (δ : ∀ i, Blocks F (R i))
    (Q : ∀ i, InternalInnerPresentation σ δ i) (t₀ : InternalRefinementParameters R)
    (p : B.Levi F) {φ : B.Levi F → ℂ}
    (hφ : φ ∈ leviSpan (fun i => inducedKFinite (δ i) (internalInnerParameter t₀ i))) :
    Differentiable ℂ fun t => tensorOp (extendInternalInnerNumerator σ δ Q t₀ t) φ p := by
  refine leviSpan_induction (p := fun φ => Differentiable ℂ fun t =>
    tensorOp (extendInternalInnerNumerator σ δ Q t₀ t) φ p) (fun g hg => ?_) ?_ ?_ ?_ hφ
  · simp only [tensorOp_prodFun, prodFun]
    apply differentiable_finset_product (Finset.univ : Finset (Fin B.length))
    intro i _
    have he (t : InternalRefinementParameters R) :
        extendInternalInnerNumerator σ δ Q t₀ t i (g i) (p i) =
          (((Q i).num (internalInnerParameter t i)).val
            (changeExponents (R i) (δ i) (internalInnerParameter t₀ i)
              (internalInnerParameter t i) ⟨g i, hg i⟩)).val (p i) := by
      rw [extendInternalInnerNumerator, extendLinear_apply_of_mem _ _ (hg i)]
      rfl
    simp only [he]
    exact ((Q i).differentiable_num_eval_changeExponents
      (differentiable_pi.2 fun j => differentiable_apply ((σ i).symm j))
      (internalInnerParameter t₀ i) ⟨g i, hg i⟩ (p i)).comp
        (differentiable_pi.2 fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (R l).length))
  · simp only [map_zero, Pi.zero_apply]
    exact differentiable_const 0
  · intro φ ψ hφ hψ
    simp only [map_add, Pi.add_apply]
    exact hφ.add hψ
  · intro a φ hφ
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact (differentiable_const _).mul hφ

/-- The unnormalized slice identity after clearing the inner and fine denominators. -/
def InternalRefinementUnnormalizedSliceStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]
    (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (δ : ∀ i, Blocks F (R i))
    (P : InternalRefinementPresentation σ δ) (Q : ∀ i, InternalInnerPresentation σ δ i),
    IsUnnormalizedPresentation μ (internalRefinementPermutation B R σ) (flattenedBlocks δ) P →
    (∀ i, IsUnnormalizedPresentation μ (σ i) (δ i) (Q i)) →
    ∀ (s : Fin B.length → ℂ) (t₀ : InternalRefinementParameters R)
      (f : inducedKFinite (flattenedBlocks δ) (internalFineParameter s t₀)) (z : unitaryCompact F N),
      slice B s f.val z.val ∈ leviSpan (fun i => inducedKFinite (δ i) (internalInnerParameter t₀ i)) →
      ∀ t : InternalRefinementParameters R,
        let θ := internalFineParameter s t
        let g := changeExponents (B.flatten R) (flattenedBlocks δ) (internalFineParameter s t₀) θ f
        (∏ i, (Q i).den (internalInnerParameter t i)) • slice B s ((P.num θ).val g).val z.val =
          P.den θ • tensorOp (extendInternalInnerNumerator σ δ Q t₀ t) (slice B s f.val z.val)

set_option maxHeartbeats 4800000 in
theorem internalRefinementUnnormalizedSlice : InternalRefinementUnnormalizedSliceStatement := by
  intro F _ _ μ _ N B R σ δ P Q hP hQ s t₀ f z hf
  let D := B.flatten R
  let w := internalRefinementPermutation B R σ
  let ρ := flattenedBlocks δ
  let θ := internalFineParameter s (R := R)
  let φ := slice B s f.val z.val
  let g (t : InternalRefinementParameters R) := changeExponents D ρ (θ t₀) (θ t) f
  let L (t : InternalRefinementParameters R) := extendInternalInnerNumerator σ δ Q t₀ t
  let d (t : InternalRefinementParameters R) := ∏ i, (Q i).den (internalInnerParameter t i)
  obtain ⟨c, hc⟩ := hP
  choose c' hc' using hQ
  let I (i : Fin B.length) := {q // q ∈ permutationInversions (R i).length (σ i)}
  let U : Set (InternalRefinementParameters R) := ⋂ (i : Fin B.length) (q : I i),
    {t | max c (c' i) < (t ⟨i, q.val.1⟩ - t ⟨i, q.val.2⟩).re}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro q
    exact isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply _).sub (continuous_apply _)))
  let tTest (q : Σ i, Fin (R i).length) : ℂ :=
    ((-(max (max c (c' q.1)) 0 + 1) * (q.2.val : ℝ) : ℝ) : ℂ)
  have hTest : tTest ∈ U := by
    apply Set.mem_iInter.mpr
    intro i
    apply Set.mem_iInter.mpr
    intro q
    have hb := ((mem_permutationInversions_iff _ _ _).mp q.property).1
    have hgap : (q.val.1.val : ℝ) + 1 ≤ (q.val.2.val : ℝ) := by
      exact_mod_cast (show q.val.1.val + 1 ≤ q.val.2.val from hb)
    change max c (c' i) < (tTest ⟨i, q.val.1⟩ - tTest ⟨i, q.val.2⟩).re
    simp only [tTest, Complex.sub_re, Complex.ofReal_re]
    have hle := le_max_left (max c (c' i)) 0
    have hnonneg := le_max_right (max c (c' i)) 0
    nlinarith [mul_nonneg (show 0 ≤ max (max c (c' i)) 0 + 1 by linarith)
      (show 0 ≤ (q.val.2.val : ℝ) - (q.val.1.val : ℝ) - 1 by linarith)]
  have hOn (t : InternalRefinementParameters R) (ht : t ∈ U) :
      d t • slice B s ((P.num (θ t)).val (g t)).val z.val = P.den (θ t) • tensorOp (L t) φ := by
    have hinner (i : Fin B.length) (q : Fin (R i).length × Fin (R i).length)
        (hq : q ∈ permutationInversions (R i).length (σ i)) :
        max c (c' i) < (internalInnerParameter t i q.1 - internalInnerParameter t i q.2).re :=
      Set.mem_iInter.mp (Set.mem_iInter.mp ht i) ⟨q, hq⟩
    have hFine (q : Fin D.length × Fin D.length) (hq : q ∈ permutationInversions D.length w) :
        c < (θ t q.1 - θ t q.2).re := by
      rcases q with ⟨a, b⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := (B.flattenBlockEquiv R).surjective a
      obtain ⟨⟨i', j'⟩, rfl⟩ := (B.flattenBlockEquiv R).surjective b
      obtain ⟨rfl, hj⟩ := (mem_blockDiagonal_inversions_iff B R σ i i' j j').mp hq
      change c < (internalFineParameter s t _ - internalFineParameter s t _).re
      rw [internalFineParameter_position, internalFineParameter_position, add_sub_add_left_eq_sub]
      exact (le_max_left c (c' i)).trans_lt (hinner i (j, j') ((mem_permutationInversions_iff _ _ _).mpr hj))
    obtain ⟨hdP, hPval⟩ := hc (θ t) hFine
    have hI (i : Fin B.length) := hc' i (internalInnerParameter t i) fun p hp =>
      (le_max_right c (c' i)).trans_lt (hinner i p hp)
    let A (i : Fin B.length) := (Q i).value (internalInnerParameter t i)
    let E := extendInternalRefinementMap σ δ (internalInnerParameter t) A
    let T := extendInnerParameterChange δ (internalInnerParameter t₀) (internalInnerParameter t)
    have hG : slice B s (g t).val z.val = tensorOp T φ :=
      refinedParameterTransport F N B R δ s (internalInnerParameter t₀) (internalInnerParameter t) f z hf
    have hMap (i : Fin B.length) (v : GeneralLinear (B.size i) F → ℂ)
        (hv : v ∈ inducedKFinite (δ i) (internalInnerParameter t₀ i)) :
        T i v ∈ inducedKFinite (δ i) (internalInnerParameter t i) := by
      dsimp only [T]
      rw [extendInnerParameterChange, extendLinear_apply_of_mem _ _ hv]
      exact (changeExponents (R i) (δ i) (internalInnerParameter t₀ i)
        (internalInnerParameter t i) ⟨v, hv⟩).property
    have hTf : slice B s (g t).val z.val ∈ leviSpan (fun i => inducedKFinite (δ i)
        (internalInnerParameter t i)) := by
      rw [hG]
      exact tensorOp_mem (B := B) (L := T) hMap hf
    have hint := (internalRefinementSliceIntegral F μ N B R σ δ (internalInnerParameter t) s A
      (fun i => (hI i).2) (g t).val z.val hTf).2
    have hRaw : internalRefinementIntegral σ μ (g t).val = ((P.value (θ t)).val (g t)).val := by
      funext x
      exact (hPval (g t) x).2
    rw [hRaw, hG] at hint
    have hcomp (i : Fin B.length) (v : GeneralLinear (B.size i) F → ℂ)
        (hv : v ∈ inducedKFinite (δ i) (internalInnerParameter t₀ i)) :
        E i (T i v) = ((Q i).den (internalInnerParameter t i))⁻¹ • L t i v := by
      let v₀ := (⟨v, hv⟩ : inducedKFinite (δ i) (internalInnerParameter t₀ i))
      let v₁ := changeExponents (R i) (δ i) (internalInnerParameter t₀ i) (internalInnerParameter t i) v₀
      have hT : T i v = v₁.val := extendLinear_apply_of_mem _ _ hv
      rw [hT]
      change extendLinear (inducedKFinite (δ i) (internalInnerParameter t i)) _ v₁.val = _
      dsimp only [L]
      rw [extendLinear_apply, extendInternalInnerNumerator, extendLinear_apply_of_mem _ _ hv]
      rfl
    rw [tensorOp_comp_scaled (B := B) (U := fun i => inducedKFinite (δ i) (internalInnerParameter t₀ i))
      E T (L t) (fun i => ((Q i).den (internalInnerParameter t i))⁻¹) hcomp hf,
      Finset.prod_inv_distrib] at hint
    have hValue : slice B s ((P.value (θ t)).val (g t)).val z.val =
        (P.den (θ t))⁻¹ • slice B s ((P.num (θ t)).val (g t)).val z.val :=
      (sliceLinear (B := B) s z.val).map_smul (P.den (θ t))⁻¹ ((P.num (θ t)).val (g t)).val
    rw [hValue] at hint
    funext p
    have hh := congrFun hint p
    have hd : d t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hI i).1
    change (P.den (θ t))⁻¹ * slice B s ((P.num (θ t)).val (g t)).val z.val p =
      (d t)⁻¹ * tensorOp (L t) φ p at hh
    exact clear_scalar_denominators hdP hd hh
  intro t
  funext p
  let left (t : InternalRefinementParameters R) := d t * slice B s ((P.num (θ t)).val (g t)).val z.val p
  let right (t : InternalRefinementParameters R) := P.den (θ t) * tensorOp (L t) φ p
  have hθ : Differentiable ℂ θ := by
    apply differentiable_pi.mpr
    intro j
    exact (differentiable_const _).add (differentiable_apply ((B.flattenBlockEquiv R).symm j))
  have hl : Differentiable ℂ left := by
    have hd : Differentiable ℂ d := by
      change Differentiable ℂ fun t : InternalRefinementParameters R => ∏ i, (Q i).den (internalInnerParameter t i)
      apply differentiable_finset_product (Finset.univ : Finset (Fin B.length))
      intro i _
      exact (Q i).den_differentiable.comp
        (differentiable_pi.mpr fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (R l).length))
    have hn := P.differentiable_num_eval_changeExponents
      (differentiable_pi.mpr fun j => differentiable_apply (w.symm j)) (θ t₀) f (B.leviEmbedding F p * z.val)
    exact hd.mul ((differentiable_const _).mul (hn.comp hθ))
  have hr : Differentiable ℂ right := (P.den_differentiable.comp hθ).mul
    (differentiable_internalInnerNumerator_tensor σ δ Q t₀ p hf)
  have hzero : (fun t => left t - right t) = 0 := eq_zero_of_eventuallyEq_zero (hl.sub hr)
    (Filter.eventually_of_mem (hU.mem_nhds hTest) fun t ht => sub_eq_zero.mpr (congrFun (hOn t ht) p))
  exact sub_eq_zero.mp (congrFun hzero t)

end Langlands.NormalizedIntertwining.Archimedean
