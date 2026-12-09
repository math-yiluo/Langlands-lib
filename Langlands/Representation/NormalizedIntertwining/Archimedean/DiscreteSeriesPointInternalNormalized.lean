import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalNormalized

/-! # Regular normalized values on coarse slices of a refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor MeasureTheory
open private tensorOp_smul_of_eqOn cancel_dense_scalar cleared_normalized_tensor
  changeExponents_same from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalNormalized
open private differentiable_internalInnerNumerator_tensor from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalContinuation
open private differentiable_finset_product from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 5800000 in
/-- On a coarse compact slice, a regular fine normalized value for an internal
permutation acts by the tensor of the regular inner normalized values. -/
def InternalRefinementNormalizedSliceStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) (a : Fˣ)
    [SigmaFinite (S.selfDualMeasure a).measure] (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (δ : ∀ i, Blocks F (R i))
    (d : ∀ i, Fin (R i).length → List S.Param)
    (P P₀ : InternalRefinementPresentation σ δ) (Q Q₀ : ∀ i, InternalInnerPresentation σ δ i),
    let w := internalRefinementPermutation B R σ
    let D (j : Fin (B.flatten R).length) :=
      let p := (B.flattenBlockEquiv R).symm j
      d p.1 p.2
    IsUnnormalizedPresentation (S.selfDualMeasure a) w (flattenedBlocks δ) P₀ →
    (∀ i, IsUnnormalizedPresentation (S.selfDualMeasure a) (σ i) (δ i) (Q₀ i)) →
    (∀ t, (normalizingNumerator S w D t * P₀.den t) • P.num t =
      (P.den t * normalizingDenominator S w D a t) • P₀.num t) →
    (∀ i t, (normalizingNumerator S (σ i) (d i) t * (Q₀ i).den t) • (Q i).num t =
      ((Q i).den t * normalizingDenominator S (σ i) (d i) a t) • (Q₀ i).num t) →
    (∃ t, normalizingNumerator S w D t ≠ 0) →
    ∀ (s : Fin B.length → ℂ) (t₀ : InternalRefinementParameters R),
      P.IsRegularAt (internalFineParameter s t₀) →
      (∀ i, (Q i).IsRegularAt (internalInnerParameter t₀ i)) →
      ∀ (f : inducedKFinite (flattenedBlocks δ) (internalFineParameter s t₀)) (z : unitaryCompact F N),
        slice B s f.val z.val ∈ leviSpan (fun i => inducedKFinite (δ i) (internalInnerParameter t₀ i)) →
        slice B s ((P.value (internalFineParameter s t₀)).val f).val z.val =
          tensorOp (extendInternalRefinementMap σ δ (internalInnerParameter t₀)
            (fun i => (Q i).value (internalInnerParameter t₀ i))) (slice B s f.val z.val)

set_option maxHeartbeats 5800000 in
theorem internalRefinementNormalizedSlice : InternalRefinementNormalizedSliceStatement := by
  intro F _ _ S a _ N B R σ δ d P P₀ Q Q₀ w D hP₀ hQ₀ hP hQ hα s t₀ hPreg hQreg f z hf
  classical
  let θ := internalFineParameter s (R := R)
  let φ := slice B s f.val z.val
  let g (t : InternalRefinementParameters R) := changeExponents (B.flatten R) (flattenedBlocks δ) (θ t₀) (θ t) f
  let p (t : InternalRefinementParameters R) := P₀.den (θ t)
  let q (t : InternalRefinementParameters R) := ∏ i, (Q₀ i).den (internalInnerParameter t i)
  let p' (t : InternalRefinementParameters R) := P.den (θ t)
  let q' (t : InternalRefinementParameters R) := ∏ i, (Q i).den (internalInnerParameter t i)
  let α (t : InternalRefinementParameters R) := normalizingNumerator S w D (θ t)
  let β (t : InternalRefinementParameters R) := normalizingDenominator S w D a (θ t)
  let X (t : InternalRefinementParameters R) := slice B s ((P.num (θ t)).val (g t)).val z.val
  let Y (t : InternalRefinementParameters R) := slice B s ((P₀.num (θ t)).val (g t)).val z.val
  let Z (t : InternalRefinementParameters R) := tensorOp (extendInternalInnerNumerator σ δ Q t₀ t) φ
  let W (t : InternalRefinementParameters R) := tensorOp (extendInternalInnerNumerator σ δ Q₀ t₀ t) φ
  have hX (t : InternalRefinementParameters R) : (α t * p t) • X t = (p' t * β t) • Y t := by
    let L := sliceLinear (B := B) s z.val
    change (α t * p t) • L ((P.num (θ t)).val (g t)).val =
      (p' t * β t) • L ((P₀.num (θ t)).val (g t)).val
    rw [← L.map_smul, ← L.map_smul]
    exact congrArg (fun A => L (A.val (g t)).val) (hP (θ t))
  have hY (t : InternalRefinementParameters R) : q t • Y t = p t • W t :=
    internalRefinementUnnormalizedSlice F (S.selfDualMeasure a) N B R σ δ P₀ Q₀ hP₀ hQ₀ s t₀ f z hf t
  have hZ (t : InternalRefinementParameters R) : (α t * q t) • Z t = (q' t * β t) • W t := by
    let αi (i : Fin B.length) := normalizingNumerator S (σ i) (d i) (internalInnerParameter t i)
    let βi (i : Fin B.length) := normalizingDenominator S (σ i) (d i) a (internalInnerParameter t i)
    have hs := internalRefinementScalarFactors F S a N B R σ d (internalInnerParameter t) s
    dsimp only at hs
    have ht : (fun j => let v := (B.flattenBlockEquiv R).symm j
        internalInnerParameter t v.1 v.2 + s v.1) = θ t := by
      funext j
      exact add_comm _ _
    rw [ht] at hs
    have hαt : α t = ∏ i, αi i := hs.1
    have hβt : β t = ∏ i, βi i := hs.2
    rw [hαt, hβt]
    unfold q q'
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hLocal (i : Fin B.length) (x : GeneralLinear (B.size i) F → ℂ)
        (hx : x ∈ inducedKFinite (δ i) (internalInnerParameter t₀ i)) :
        (αi i * (Q₀ i).den (internalInnerParameter t i)) • extendInternalInnerNumerator σ δ Q t₀ t i x =
          ((Q i).den (internalInnerParameter t i) * βi i) • extendInternalInnerNumerator σ δ Q₀ t₀ t i x := by
      simp only [extendInternalInnerNumerator, extendLinear_apply_of_mem _ _ hx]
      exact congrArg (fun A : InternalRefinementMap σ δ (internalInnerParameter t) i =>
        (A.val (changeExponents (R i) (δ i) (internalInnerParameter t₀ i)
          (internalInnerParameter t i) ⟨x, hx⟩)).val) (hQ i (internalInnerParameter t i))
    exact tensorOp_smul_of_eqOn _ _ _ _ hLocal hf
  have hθ : Differentiable ℂ θ := by
    exact differentiable_pi.2 fun j =>
      (differentiable_const _).add (differentiable_apply ((B.flattenBlockEquiv R).symm j))
  have hθsurj : Function.Surjective θ := by
    intro v
    refine ⟨fun j => v (B.flattenBlockEquiv R j) - s j.1, ?_⟩
    funext j
    change s ((B.flattenBlockEquiv R).symm j).1 +
      (v (B.flattenBlockEquiv R ((B.flattenBlockEquiv R).symm j)) -
        s ((B.flattenBlockEquiv R).symm j).1) = v j
    rw [Equiv.apply_symm_apply]
    ring
  have hv (i : Fin B.length) :
      Differentiable ℂ (fun t : InternalRefinementParameters R => internalInnerParameter t i) :=
    differentiable_pi.2 fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (R l).length)
  have hp := P₀.den_differentiable.comp hθ
  have hq : Differentiable ℂ q :=
    differentiable_finset_product Finset.univ fun i _ => (Q₀ i).den_differentiable.comp (hv i)
  have hpDense : Dense {t | p t ≠ 0} := by
    obtain ⟨v, hv⟩ := P₀.den_ne_zero
    obtain ⟨t, rfl⟩ := hθsurj v
    exact dense_ne_zero_of_differentiable hp ⟨t, hv⟩
  have hqDense : Dense {t | q t ≠ 0} := by
    choose v hv' using fun i => (Q₀ i).den_ne_zero
    exact dense_ne_zero_of_differentiable hq
      ⟨fun j => v j.1 j.2, Finset.prod_ne_zero_iff.mpr fun i _ => hv' i⟩
  have hαdiff := (normalizingNumerator_differentiable w D).comp hθ
  have hαDense : Dense {t | α t ≠ 0} := by
    obtain ⟨v, hv⟩ := hα
    obtain ⟨t, rfl⟩ := hθsurj v
    exact dense_ne_zero_of_differentiable hαdiff ⟨t, hv⟩
  have hq' : Continuous q' := continuous_finsetProd _ fun i _ =>
    ((Q i).den_differentiable.comp (hv i)).continuous
  have hEq (b : B.Levi F) (t : InternalRefinementParameters R) :
      q' t * X t b = p' t * Z t b := by
    let l (t : InternalRefinementParameters R) := q' t * X t b
    let r (t : InternalRefinementParameters R) := p' t * Z t b
    have hn := P.differentiable_num_eval_changeExponents
      (differentiable_pi.2 fun j => differentiable_apply (w.symm j)) (θ t₀) f (B.leviEmbedding F b * z.val)
    have hl : Continuous l := hq'.mul (continuous_const.mul (hn.comp hθ).continuous)
    have hr : Continuous r := (P.den_differentiable.comp hθ).continuous.mul
      (differentiable_internalInnerNumerator_tensor σ δ Q t₀ b hf).continuous
    change l t = r t
    refine cancel_dense_scalar hαDense hl hr (fun v => ?_) t
    refine cancel_dense_scalar hqDense (hαdiff.continuous.mul hl) (hαdiff.continuous.mul hr) (fun u => ?_) v
    refine cancel_dense_scalar hpDense (hq.continuous.mul (hαdiff.continuous.mul hl))
      (hq.continuous.mul (hαdiff.continuous.mul hr)) (fun j => ?_) u
    exact cleared_normalized_tensor (congrFun (hX j) b) (congrFun (hY j) b) (congrFun (hZ j) b)
  have hg₀ : g t₀ = f := changeExponents_same f
  have hValue : slice B s ((P.value (θ t₀)).val f).val z.val = (p' t₀)⁻¹ • X t₀ := by
    unfold X
    rw [hg₀]
    exact (sliceLinear (B := B) s z.val).map_smul (p' t₀)⁻¹ ((P.num (θ t₀)).val f).val
  let A (i : Fin B.length) := (Q i).value (internalInnerParameter t₀ i)
  have hValInner : tensorOp (extendInternalRefinementMap σ δ (internalInnerParameter t₀) A) φ =
      (q' t₀)⁻¹ • Z t₀ := by
    have hLocal (i : Fin B.length) (x : GeneralLinear (B.size i) F → ℂ)
        (hx : x ∈ inducedKFinite (δ i) (internalInnerParameter t₀ i)) :
        (1 : ℂ) • extendInternalRefinementMap σ δ (internalInnerParameter t₀) A i x =
          ((Q i).den (internalInnerParameter t₀ i))⁻¹ • extendInternalInnerNumerator σ δ Q t₀ t₀ i x := by
      simp only [one_smul, extendInternalRefinementMap, extendInternalInnerNumerator,
        extendLinear_apply_of_mem _ _ hx, LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrArg (fun y => ((Q i).den (internalInnerParameter t₀ i))⁻¹ •
        (((Q i).num (internalInnerParameter t₀ i)).val y).val)
        (changeExponents_same (π := δ i) ⟨x, hx⟩).symm
    have he := tensorOp_smul_of_eqOn (B := B) (extendInternalRefinementMap σ δ (internalInnerParameter t₀) A)
      (extendInternalInnerNumerator σ δ Q t₀ t₀) (fun _ => 1)
      (fun i : Fin B.length => ((Q i).den (internalInnerParameter t₀ i))⁻¹) hLocal (φ := φ) hf
    change tensorOp (extendInternalRefinementMap σ δ (internalInnerParameter t₀) A) φ =
      (∏ i : Fin B.length, (Q i).den (internalInnerParameter t₀ i))⁻¹ •
        tensorOp (extendInternalInnerNumerator σ δ Q t₀ t₀) φ
    rw [← Finset.prod_inv_distrib]
    simp only [Finset.prod_const_one, one_smul] at he
    exact he
  change slice B s ((P.value (θ t₀)).val f).val z.val =
    tensorOp (extendInternalRefinementMap σ δ (internalInnerParameter t₀) A) φ
  rw [hValue, hValInner]
  have hp'₀ : p' t₀ ≠ 0 := hPreg
  have hq'₀ : q' t₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hQreg i
  funext b
  change (p' t₀)⁻¹ * X t₀ b = (q' t₀)⁻¹ * Z t₀ b
  field_simp
  simpa only [mul_comm (q' t₀) (X t₀ b)] using hEq b t₀

end Langlands.NormalizedIntertwining.Archimedean
