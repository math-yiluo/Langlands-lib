import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation

/-!
# Normalized values of simultaneous segment reversal

The normalization equations and the unnormalized tensor slice identity imply
the normalized slice identity, including at points where an unnormalized
presentation has a vanishing denominator.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem tensorOp_smul_of_eqOn
    {U : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (L M : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (GeneralLinear (B.size i) F → ℂ)) (c d : Fin B.length → ℂ)
    (h : ∀ i g, g ∈ U i → c i • L i g = d i • M i g)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    (∏ i, c i) • tensorOp L φ = (∏ i, d i) • tensorOp M φ := by
  refine leviSpan_induction (p := fun φ =>
    (∏ i, c i) • tensorOp L φ = (∏ i, d i) • tensorOp M φ) (fun g hg => ?_) ?_ ?_ ?_ hφ
  · rw [tensorOp_prodFun, tensorOp_prodFun]
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, prodFun]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun (h i (g i) (hg i)) (b i)
  · simp only [map_zero, smul_zero]
  · intro f g hf hg
    simp only [map_add, smul_add, hf, hg]
  · intro a f hf
    simp only [map_smul, smul_comm _ a, hf]

private theorem cancel_dense_scalar {X : Type*} [TopologicalSpace X] {c l r : X → ℂ}
    (hd : Dense {x | c x ≠ 0}) (hl : Continuous l) (hr : Continuous r)
    (h : ∀ x, c x * l x = c x * r x) (x : X) : l x = r x := by
  have he : {x | c x ≠ 0} ⊆ {x | l x = r x} := fun a ha =>
    mul_left_cancel₀ ha (h a)
  have hh := closure_minimal he (isClosed_eq hl hr)
  rw [hd.closure_eq] at hh
  exact hh (Set.mem_univ x)

private theorem cleared_normalized_tensor {α β p q p' q' X Y Z W : ℂ}
    (hX : α * p * X = p' * β * Y) (hY : q * Y = p * W)
    (hZ : α * q * Z = q' * β * W) :
    p * (q * (α * (q' * X))) = p * (q * (α * (p' * Z))) := by
  calc
    p * (q * (α * (q' * X))) = q' * q * (α * p * X) := by ring
    _ = q' * q * (p' * β * Y) := by rw [hX]
    _ = q' * p' * β * (q * Y) := by ring
    _ = q' * p' * β * (p * W) := by rw [hY]
    _ = p' * p * (q' * β * W) := by ring
    _ = p' * p * (α * q * Z) := by rw [hZ]
    _ = p * (q * (α * (p' * Z))) := by ring

variable {m : ℕ} (n k : Fin m → ℕ)

local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k

/-- Put the lists of parameters of the individual blocks into fine position order. -/
abbrev segmentFineBlockParameters {D : Type*} (ds : ∀ i, Fin (k i + 1) → D)
    (j : Fin (∑ i, (k i + 1))) : D :=
  let q := (segmentPosition k).symm j
  ds q.1 q.2

private theorem continuous_innerNumerator_tensor (π : ∀ i, Block F (n i + 1))
    (Q : ∀ i, SegmentInnerReversalPresentation n k π i) (u₀ : SegmentInnerParameters k)
    (b : (C₀).Levi F) {φ : (C₀).Levi F → ℂ}
    (hφ : φ ∈ leviSpan (fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i))) :
    Continuous fun u => tensorOp (extendInnerReversalNumerator n k π Q u₀ u) φ b := by
  refine leviSpan_induction (p := fun φ => Continuous fun u =>
    tensorOp (extendInnerReversalNumerator n k π Q u₀ u) φ b) (fun g hg => ?_) ?_ ?_ ?_ hφ
  · simp only [tensorOp_prodFun, prodFun]
    refine continuous_finsetProd _ fun i _ => ?_
    have he (u : SegmentInnerParameters k) :
        extendInnerReversalNumerator n k π Q u₀ u i (g i) (b i) =
          (((Q i).num (innerParameter k u i)).val
            (changeExponents (S₀ i) (segmentInnerData n k π i) (innerParameter k u₀ i)
              (innerParameter k u i) ⟨g i, hg i⟩)).val (b i) := by
      rw [extendInnerReversalNumerator, extendLinear_apply_of_mem _ _ (hg i)]
      rfl
    simp only [he]
    exact (((Q i).differentiable_num_eval_changeExponents (by
      exact differentiable_pi.2 fun j => differentiable_apply (Fin.revPerm.symm j))
      (innerParameter k u₀ i) ⟨g i, hg i⟩ (b i)).comp
        (differentiable_pi.2 fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (k l + 1)))).continuous
  · simp only [map_zero, Pi.zero_apply]
    exact continuous_const
  · intro φ ψ hφ hψ
    simp only [map_add, Pi.add_apply]
    exact hφ.add hψ
  · intro a φ hφ
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact continuous_const.mul hφ

private theorem changeExponents_same {π : Blocks F B} {t : Fin B.length → ℂ}
    (f : inducedKFinite π t) : changeExponents B π t t f = f := by
  apply compactRestriction_injective t
  exact compactRestriction_changeExponents B π t t f

set_option maxHeartbeats 5800000 in
/-- The value of normalized simultaneous reversal on a coarse compact slice
is the tensor of the normalized inner values when the parameter lists match. -/
def SegmentReversalNormalizedSliceOfMatchingParametersStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) (a : Fˣ)
    [SigmaFinite (S.selfDualMeasure a).measure] (m : ℕ) (n k : Fin m → ℕ)
    (π : ∀ i, Block F (n i + 1))
    (ds : ∀ i, Fin (k i + 1) → List S.Param)
    (P P₀ : SegmentFullReversalPresentation n k π)
    (Q Q₀ : ∀ i, SegmentInnerReversalPresentation n k π i),
    IsUnnormalizedPresentation (S.selfDualMeasure a) (segmentReversal k) (segmentBlocks k π) P₀ →
    (∀ i, IsUnnormalizedPresentation (S.selfDualMeasure a) Fin.revPerm
      (segmentInnerData n k π i) (Q₀ i)) →
    (∀ t, (normalizingNumerator S (segmentReversal k) (segmentFineBlockParameters k ds) t * P₀.den t) •
      P.num t = (P.den t * normalizingDenominator S (segmentReversal k)
        (segmentFineBlockParameters k ds) a t) • P₀.num t) →
    (∀ i t, (normalizingNumerator S Fin.revPerm (ds i) t * (Q₀ i).den t) • (Q i).num t =
      ((Q i).den t * normalizingDenominator S Fin.revPerm (ds i) a t) • (Q₀ i).num t) →
    ∀ (s : Fin m → ℂ) (u₀ : SegmentInnerParameters k),
      normalizingNumerator S (segmentReversal k) (segmentFineBlockParameters k ds)
        (segmentFineParameter n k s u₀) ≠ 0 →
      P.IsRegularAt (segmentFineParameter n k s u₀) →
      (∀ i, (Q i).IsRegularAt (innerParameter k u₀ i)) →
      ∀ (f : inducedKFinite (segmentBlocks k π) (segmentFineParameter n k s u₀))
        (z : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))),
        slice (segmentBlockShape n k) s f.val z.val ∈ leviSpan
          (fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i)) →
        slice (segmentBlockShape n k) s ((P.value (segmentFineParameter n k s u₀)).val f).val z.val =
          tensorOp (extendSegmentInnerReversal n k π (innerParameter k u₀)
            (fun i => (Q i).value (innerParameter k u₀ i))) (slice (segmentBlockShape n k) s f.val z.val)

set_option maxHeartbeats 5800000 in
theorem segmentReversalNormalizedSlice_of_matchingParameters :
    SegmentReversalNormalizedSliceOfMatchingParametersStatement := by
  intro F _ _ S a _ m n k π ds P P₀ Q Q₀ hP₀ hQ₀ hP hQ s u₀ hα hPreg hQreg f z hf
  classical
  let C := segmentBlockShape n k
  let D := segmentShape n k
  let R := segmentRefinement n k
  let w := segmentReversal k
  let θ := segmentFineParameter n k s
  let φ := slice C s f.val z.val
  let g (u : SegmentInnerParameters k) := changeExponents D (segmentBlocks k π) (θ u₀) (θ u) f
  let p (u : SegmentInnerParameters k) := P₀.den (θ u)
  let q (u : SegmentInnerParameters k) := ∏ i, (Q₀ i).den (innerParameter k u i)
  let p' (u : SegmentInnerParameters k) := P.den (θ u)
  let q' (u : SegmentInnerParameters k) := ∏ i, (Q i).den (innerParameter k u i)
  let α (u : SegmentInnerParameters k) := normalizingNumerator S w (segmentFineBlockParameters k ds) (θ u)
  let β (u : SegmentInnerParameters k) := normalizingDenominator S w (segmentFineBlockParameters k ds) a (θ u)
  let X (u : SegmentInnerParameters k) := slice C s ((P.num (θ u)).val (g u)).val z.val
  let Y (u : SegmentInnerParameters k) := slice C s ((P₀.num (θ u)).val (g u)).val z.val
  let Z (u : SegmentInnerParameters k) := tensorOp (extendInnerReversalNumerator n k π Q u₀ u) φ
  let W (u : SegmentInnerParameters k) := tensorOp (extendInnerReversalNumerator n k π Q₀ u₀ u) φ
  have hX (u : SegmentInnerParameters k) : (α u * p u) • X u = (p' u * β u) • Y u := by
    let L := sliceLinear (B := C) s z.val
    change (α u * p u) • L ((P.num (θ u)).val (g u)).val =
      (p' u * β u) • L ((P₀.num (θ u)).val (g u)).val
    rw [← L.map_smul, ← L.map_smul]
    exact congrArg (fun A => L (A.val (g u)).val) (hP (θ u))
  have hY (u : SegmentInnerParameters k) : q u • Y u = p u • W u :=
    segmentReversalUnnormalizedSlice F (S.selfDualMeasure a) m n k π P₀ Q₀ hP₀ hQ₀ s u₀ f z hf u
  have hZ (u : SegmentInnerParameters k) : (α u * q u) • Z u = (q' u * β u) • W u := by
    let αi (i : Fin m) := normalizingNumerator S Fin.revPerm (ds i) (innerParameter k u i)
    let βi (i : Fin m) := normalizingDenominator S Fin.revPerm (ds i) a (innerParameter k u i)
    have hs := segmentReversalScalarFactors F S a m k ds (innerParameter k u) s
    dsimp only at hs
    have ht : (fun j => let v := (segmentPosition k).symm j
        innerParameter k u v.1 v.2 + s v.1) = θ u := by
      funext j
      exact add_comm _ _
    rw [ht] at hs
    have hαu : α u = ∏ i, αi i := hs.1
    have hβu : β u = ∏ i, βi i := hs.2
    rw [hαu, hβu]
    unfold q q'
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hLocal (i : Fin m) (x : GeneralLinear ((segmentBlockShape n k).size i) F → ℂ)
        (hx : x ∈ inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i)) :
        (αi i * (Q₀ i).den (innerParameter k u i)) • extendInnerReversalNumerator n k π Q u₀ u i x =
          ((Q i).den (innerParameter k u i) * βi i) • extendInnerReversalNumerator n k π Q₀ u₀ u i x := by
      simp only [extendInnerReversalNumerator, extendLinear_apply_of_mem _ _ hx]
      exact congrArg (fun A : SegmentInnerReversalMap n k π (innerParameter k u) i =>
        (A.val (changeExponents (R i) (segmentInnerData n k π i) (innerParameter k u₀ i)
          (innerParameter k u i) ⟨x, hx⟩)).val) (hQ i (innerParameter k u i))
    exact tensorOp_smul_of_eqOn _ _ _ _ hLocal hf
  have hθ : Differentiable ℂ θ := by
    exact differentiable_pi.2 fun j =>
      (differentiable_const _).add (differentiable_apply ((segmentPosition k).symm j))
  have hθsurj : Function.Surjective θ := by
    intro t
    refine ⟨fun j => t (segmentPosition k j) - s j.1, ?_⟩
    funext j
    change s ((segmentPosition k).symm j).1 +
      (t (segmentPosition k ((segmentPosition k).symm j)) - s ((segmentPosition k).symm j).1) = t j
    rw [Equiv.apply_symm_apply]
    ring
  have hv (i : Fin m) : Differentiable ℂ (fun u : SegmentInnerParameters k => innerParameter k u i) :=
    differentiable_pi.2 fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (k l + 1))
  have hp := P₀.den_differentiable.comp hθ
  have hq : Differentiable ℂ q := by
    intro u
    exact (HasFDerivAt.finsetProd (g' := fun i =>
      fderiv ℂ (fun t => (Q₀ i).den (innerParameter k t i)) u)
      fun i _ => (((Q₀ i).den_differentiable.comp (hv i)) u).hasFDerivAt).differentiableAt
  have hpDense : Dense {u | p u ≠ 0} := by
    obtain ⟨t, ht⟩ := P₀.den_ne_zero
    obtain ⟨u, rfl⟩ := hθsurj t
    exact dense_ne_zero_of_differentiable hp ⟨u, ht⟩
  have hqDense : Dense {u | q u ≠ 0} := by
    choose v hv' using fun i => (Q₀ i).den_ne_zero
    exact dense_ne_zero_of_differentiable hq ⟨fun j => v j.1 j.2, Finset.prod_ne_zero_iff.mpr fun i _ => hv' i⟩
  have hαdiff := (normalizingNumerator_differentiable w (segmentFineBlockParameters k ds)).comp hθ
  have hαDense : Dense {u | α u ≠ 0} := dense_ne_zero_of_differentiable hαdiff ⟨u₀, hα⟩
  have hq' : Continuous q' := continuous_finsetProd _ fun i _ =>
    ((Q i).den_differentiable.comp (hv i)).continuous
  have hEq (b : C.Levi F) (u : SegmentInnerParameters k) :
      q' u * X u b = p' u * Z u b := by
    let l (u : SegmentInnerParameters k) := q' u * X u b
    let r (u : SegmentInnerParameters k) := p' u * Z u b
    have hn := P.differentiable_num_eval_changeExponents (by
      exact differentiable_pi.2 fun j => differentiable_apply ((segmentReversal k).symm j)) (θ u₀) f
      (C.leviEmbedding F b * z.val)
    have hl : Continuous l := hq'.mul (continuous_const.mul (hn.comp hθ).continuous)
    have hr : Continuous r := (P.den_differentiable.comp hθ).continuous.mul
      (continuous_innerNumerator_tensor n k π Q u₀ b hf)
    change l u = r u
    refine cancel_dense_scalar hαDense hl hr (fun v => ?_) u
    refine cancel_dense_scalar hqDense (hαdiff.continuous.mul hl) (hαdiff.continuous.mul hr) (fun t => ?_) v
    refine cancel_dense_scalar hpDense (hq.continuous.mul (hαdiff.continuous.mul hl))
      (hq.continuous.mul (hαdiff.continuous.mul hr)) (fun j => ?_) t
    exact cleared_normalized_tensor (congrFun (hX j) b) (congrFun (hY j) b) (congrFun (hZ j) b)
  have hg₀ : g u₀ = f := changeExponents_same f
  have hValue : slice C s ((P.value (θ u₀)).val f).val z.val = (p' u₀)⁻¹ • X u₀ := by
    unfold X
    rw [hg₀]
    exact (sliceLinear (B := C) s z.val).map_smul (p' u₀)⁻¹ ((P.num (θ u₀)).val f).val
  let A (i : Fin m) := (Q i).value (innerParameter k u₀ i)
  have hValInner : tensorOp (extendSegmentInnerReversal n k π (innerParameter k u₀) A) φ =
      (q' u₀)⁻¹ • Z u₀ := by
    have hLocal (i : Fin m) (x : GeneralLinear ((segmentBlockShape n k).size i) F → ℂ)
        (hx : x ∈ inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i)) :
        (1 : ℂ) • extendSegmentInnerReversal n k π (innerParameter k u₀) A i x =
          ((Q i).den (innerParameter k u₀ i))⁻¹ • extendInnerReversalNumerator n k π Q u₀ u₀ i x := by
      simp only [one_smul, extendSegmentInnerReversal, extendInnerReversalNumerator,
        extendLinear_apply_of_mem _ _ hx, LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrArg (fun y => ((Q i).den (innerParameter k u₀ i))⁻¹ •
        (((Q i).num (innerParameter k u₀ i)).val y).val)
        (changeExponents_same (π := segmentInnerData n k π i) ⟨x, hx⟩).symm
    have he := tensorOp_smul_of_eqOn (B := C) (extendSegmentInnerReversal n k π (innerParameter k u₀) A)
      (extendInnerReversalNumerator n k π Q u₀ u₀) (fun _ => 1)
      (fun i : Fin m => ((Q i).den (innerParameter k u₀ i))⁻¹) hLocal (φ := φ) hf
    change tensorOp (extendSegmentInnerReversal n k π (innerParameter k u₀) A) φ =
      (∏ i : Fin m, (Q i).den (innerParameter k u₀ i))⁻¹ •
        tensorOp (extendInnerReversalNumerator n k π Q u₀ u₀) φ
    rw [← Finset.prod_inv_distrib]
    simp only [Finset.prod_const_one, one_smul] at he
    exact he
  change slice C s ((P.value (θ u₀)).val f).val z.val =
    tensorOp (extendSegmentInnerReversal n k π (innerParameter k u₀) A) φ
  rw [hValue, hValInner]
  have hp'₀ : p' u₀ ≠ 0 := hPreg
  have hq'₀ : q' u₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hQreg i
  funext b
  change (p' u₀)⁻¹ * X u₀ b = (q' u₀)⁻¹ * Z u₀ b
  field_simp
  simpa only [mul_comm (q' u₀) (X u₀ b)] using hEq b u₀

end Langlands.NormalizedIntertwining.Archimedean
