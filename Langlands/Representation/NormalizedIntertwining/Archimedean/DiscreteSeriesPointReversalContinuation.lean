import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedParameterTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram

/-!
# Continuation of the unnormalized segment reversal slice formula

The tensor formula for the convergent integral extends to the entire
numerators of unnormalized presentations after clearing denominators.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis LeviTensor MeasureTheory
open Langlands.Analysis.SeveralComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}

private theorem differentiable_finset_product {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {I : Type*} [DecidableEq I] (s : Finset I) {g : I → X → ℂ}
    (hg : ∀ i ∈ s, Differentiable ℂ (g i)) : Differentiable ℂ fun x => ∏ i ∈ s, g i x := by
  intro x
  exact (HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (g i) x)
    fun i hi => (hg i hi x).hasFDerivAt).differentiableAt

private theorem inducingCharacter_differentiable_at_levi (M : B.Levi F) :
    Differentiable ℂ (fun t : Fin B.length → ℂ => inducingCharacter B t M) := by
  simp only [inducingCharacter_eq_prodFun, prodFun, detCharacter]
  apply differentiable_finset_product (Finset.univ : Finset (Fin B.length))
  intro i _
  exact ((differentiable_apply i).add (differentiable_const _)).const_cpow (.inl (by
    exact_mod_cast Units.ne_zero (normalizedDeterminantAbs F (B.size i) (M i))))

/-- The numerator, applied to a fixed compact input, has holomorphic scalar
evaluations at arbitrary group elements. -/
theorem MeromorphicFamily.differentiable_num_eval_changeExponents
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (hθ' : Differentiable ℂ θ')
    (t₀ : ι → ℂ) (f : inducedKFinite π (θ t₀)) (g : GeneralLinear N F) :
    Differentiable ℂ fun t => ((P.num t).val (changeExponents B π (θ t₀) (θ t) f)).val g := by
  obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_unitary (B := B') g
  let m := B'.leviProjection F p
  have he (t : ι → ℂ) : ((P.num t).val (changeExponents B π (θ t₀) (θ t) f)).val (p.val * k.val) =
      inducingCharacter B' (θ' t) m * P.chartNumerator t (compactRestriction f) k m := by
    rw [apply_parabolic_mul_unitary, P.chart, compactRestriction_changeExponents]
  simp only [he]
  exact ((inducingCharacter_differentiable_at_levi m).comp hθ').mul
    (P.chartNumerator_differentiable (compactRestriction f) k m)

private theorem MeromorphicFamily.slice_value
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ) (f : inducedKFinite π (θ t))
    (C : BlockShape N) (s : Fin C.length → ℂ) (k : GeneralLinear N F) :
    slice C s ((P.value t).val f).val k = (P.den t)⁻¹ • slice C s ((P.num t).val f).val k :=
  (sliceLinear (B := C) s k).map_smul (P.den t)⁻¹ ((P.num t).val f).val

private theorem tensorOp_comp_scaled
    {U : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (A D L : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ))
    (d : Fin B.length → ℂ) (h : ∀ i g, g ∈ U i → A i (D i g) = d i • L i g)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp A (tensorOp D φ) = (∏ i, d i) • tensorOp L φ := by
  refine leviSpan_induction (p := fun φ => tensorOp A (tensorOp D φ) =
    (∏ i, d i) • tensorOp L φ) (fun u hu => ?_) ?_ ?_ ?_ hφ
  · rw [tensorOp_prodFun, tensorOp_prodFun, tensorOp_prodFun]
    funext p
    simp only [prodFun, h _ _ (hu _), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  · simp only [map_zero, smul_zero]
  · intro f g hf hg
    rw [map_add, map_add, map_add, hf, hg, smul_add]
  · intro a f hf
    rw [map_smul, map_smul, map_smul, hf, smul_comm a]

private theorem clear_scalar_denominators {a b x y : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a⁻¹ * x = b⁻¹ * y) : b * x = a * y := by
  have h' := congrArg (fun z : ℂ => a * b * z) h
  calc
    b * x = a * b * (a⁻¹ * x) := by field_simp
    _ = a * b * (b⁻¹ * y) := h'
    _ = a * y := by field_simp

variable {m : ℕ} (n k : Fin m → ℕ)

local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "B₀" => segmentShape n k
local notation "w" => segmentReversal k

/-- The parameters of the individual blocks of a sequence of segments. -/
abbrev SegmentInnerParameters (k : Fin m → ℕ) := (Σ i, Fin (k i + 1)) → ℂ

/-- Restrict a vector of segment parameters to one segment. -/
abbrev innerParameter (k : Fin m → ℕ) (u : SegmentInnerParameters k) (i : Fin m) :
    Fin (k i + 1) → ℂ := fun j => u ⟨i, j⟩

/-- Combine the inner parameters with a fixed outer parameter. -/
abbrev segmentFineParameter (n k : Fin m → ℕ) (s : Fin m → ℂ)
    (u : SegmentInnerParameters k) : Fin (∑ i, (k i + 1)) → ℂ :=
  complexRefinedParameter (segmentBlockShape n k) (segmentRefinement n k) (innerParameter k u) s

private theorem segmentFineParameter_position (s : Fin m → ℂ) (u : SegmentInnerParameters k)
    (i : Fin m) (j : Fin (k i + 1)) :
    segmentFineParameter n k s u (segmentPosition k ⟨i, j⟩) = s i + u ⟨i, j⟩ := by
  change (fun q : Σ l, Fin (k l + 1) => s q.1 + u q)
    ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- A presentation of the full segment reversal before restriction of parameters. -/
abbrev SegmentFullReversalPresentation (π : ∀ i, Block F (n i + 1)) :=
  MeromorphicFamily (segmentBlocks k π) (permutedBlocks w (segmentBlocks k π)) id (permutedParameter w)

/-- A presentation of a single inner reversal. -/
abbrev SegmentInnerReversalPresentation (π : ∀ i, Block F (n i + 1)) (i : Fin m) :=
  MeromorphicFamily (segmentInnerData n k π i)
    (permutedBlocks Fin.revPerm (segmentInnerData n k π i)) id (permutedParameter Fin.revPerm)

/-- The inner map between scalar function spaces obtained by changing the input
exponent in the compact picture and applying the inner numerator. -/
def extendInnerReversalNumerator (π : ∀ i, Block F (n i + 1))
    (P : ∀ i, SegmentInnerReversalPresentation n k π i) (u₀ u : SegmentInnerParameters k)
    (i : Fin m) : (GeneralLinear ((C₀).size i) F → ℂ) →ₗ[ℂ]
      (GeneralLinear ((C₀).size i) F → ℂ) :=
  extendLinear (inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i))
    (((inducedKFinite (permutedBlocks Fin.revPerm (segmentInnerData n k π i))
      (permutedParameter Fin.revPerm (innerParameter k u i))).subtype.comp
        ((P i).num (innerParameter k u i)).val).comp
          (changeExponents (S₀ i) (segmentInnerData n k π i) (innerParameter k u₀ i) (innerParameter k u i)))

private theorem differentiable_innerNumerator_tensor (π : ∀ i, Block F (n i + 1))
    (P : ∀ i, SegmentInnerReversalPresentation n k π i) (u₀ : SegmentInnerParameters k)
    (b : (C₀).Levi F) {φ : (C₀).Levi F → ℂ}
    (hφ : φ ∈ leviSpan (fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i))) :
    Differentiable ℂ fun u => tensorOp (extendInnerReversalNumerator n k π P u₀ u) φ b := by
  refine leviSpan_induction (p := fun φ => Differentiable ℂ fun u =>
    tensorOp (extendInnerReversalNumerator n k π P u₀ u) φ b) (fun g hg => ?_) ?_ ?_ ?_ hφ
  · simp only [tensorOp_prodFun, prodFun]
    apply differentiable_finset_product (Finset.univ : Finset (Fin (C₀).length))
    intro i _
    have he (u : SegmentInnerParameters k) :
        extendInnerReversalNumerator n k π P u₀ u i (g i) (b i) =
          (((P i).num (innerParameter k u i)).val
            (changeExponents (S₀ i) (segmentInnerData n k π i) (innerParameter k u₀ i)
              (innerParameter k u i) ⟨g i, hg i⟩)).val (b i) := by
      rw [extendInnerReversalNumerator, extendLinear_apply_of_mem _ _ (hg i)]
      rfl
    simp only [he]
    exact ((P i).differentiable_num_eval_changeExponents (by
      exact differentiable_pi.2 fun j => differentiable_apply (Fin.revPerm.symm j))
      (innerParameter k u₀ i) ⟨g i, hg i⟩ (b i)).comp
        (differentiable_pi.2 fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (k l + 1)))
  · simp only [map_zero, Pi.zero_apply]
    exact differentiable_const 0
  · intro φ ψ hφ hψ
    simp only [map_add, Pi.add_apply]
    exact hφ.add hψ
  · intro a φ hφ
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact (differentiable_const _).mul hφ

variable [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]

set_option maxHeartbeats 2800000 in
/-- The cleared tensor slice formula for unnormalized reversal presentations. -/
def SegmentReversalUnnormalizedSliceStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]
    (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (P : SegmentFullReversalPresentation n k π) (Q : ∀ i, SegmentInnerReversalPresentation n k π i),
    IsUnnormalizedPresentation (B := segmentShape n k) μ (segmentReversal k) (segmentBlocks k π) P →
    (∀ i, IsUnnormalizedPresentation (B := segmentRefinement n k i)
      μ Fin.revPerm (segmentInnerData n k π i) (Q i)) →
    ∀ (s : Fin m → ℂ) (u₀ : SegmentInnerParameters k)
      (f : inducedKFinite (segmentBlocks k π) (segmentFineParameter n k s u₀))
      (z : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))),
      slice (segmentBlockShape n k) s f.val z.val ∈ leviSpan
        (fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i)) →
      ∀ u : SegmentInnerParameters k,
        let t := segmentFineParameter n k s u
        let g := changeExponents (segmentShape n k) (segmentBlocks k π) (segmentFineParameter n k s u₀) t f
        (∏ i, (Q i).den (innerParameter k u i)) •
          slice (segmentBlockShape n k) s ((P.num t).val g).val z.val =
        P.den t • tensorOp (extendInnerReversalNumerator n k π Q u₀ u)
          (slice (segmentBlockShape n k) s f.val z.val)

set_option maxHeartbeats 4800000 in
theorem segmentReversalUnnormalizedSlice : SegmentReversalUnnormalizedSliceStatement := by
  intro F _ _ μ _ m n k π P Q hP hQ s u₀ f z hf
  let C := segmentBlockShape n k
  let D := segmentShape n k
  let R := segmentRefinement n k
  let τ := segmentReversal k
  let ρ := segmentBlocks k π
  let θ := segmentFineParameter n k s
  let φ := slice C s f.val z.val
  let g (u : SegmentInnerParameters k) := changeExponents D ρ (θ u₀) (θ u) f
  let L (u : SegmentInnerParameters k) := extendInnerReversalNumerator n k π Q u₀ u
  let d (u : SegmentInnerParameters k) := ∏ i, (Q i).den (innerParameter k u i)
  obtain ⟨c, hc⟩ := hP
  choose c' hc' using hQ
  let I (i : Fin m) := {q // q ∈ permutationInversions (k i + 1) Fin.revPerm}
  let U : Set (SegmentInnerParameters k) := ⋂ (i : Fin m) (q : I i),
    {u | max c (c' i) < (u ⟨i, q.val.1⟩ - u ⟨i, q.val.2⟩).re}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro q
    exact isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply _).sub (continuous_apply _)))
  let uTest (p : Σ i, Fin (k i + 1)) : ℂ :=
    ((-(max (max c (c' p.1)) 0 + 1) * (p.2.val : ℝ) : ℝ) : ℂ)
  have hUTest : uTest ∈ U := by
    apply Set.mem_iInter.mpr
    intro i
    apply Set.mem_iInter.mpr
    intro q
    have hb := ((mem_permutationInversions_iff _ _ _).mp q.property).1
    have hgap : (q.val.1.val : ℝ) + 1 ≤ (q.val.2.val : ℝ) := by
      exact_mod_cast (show q.val.1.val + 1 ≤ q.val.2.val from hb)
    change max c (c' i) < (uTest ⟨i, q.val.1⟩ - uTest ⟨i, q.val.2⟩).re
    simp only [uTest, Complex.sub_re, Complex.ofReal_re]
    have ha := le_max_left (max c (c' i)) 0
    have hb' := le_max_right (max c (c' i)) 0
    nlinarith [mul_nonneg (show 0 ≤ max (max c (c' i)) 0 + 1 by linarith)
      (show 0 ≤ (q.val.2.val : ℝ) - (q.val.1.val : ℝ) - 1 by linarith)]
  have hOn (u : SegmentInnerParameters k) (hu : u ∈ U) :
      d u • slice C s ((P.num (θ u)).val (g u)).val z.val = P.den (θ u) • tensorOp (L u) φ := by
    have hinner (i : Fin m) (q : Fin (k i + 1) × Fin (k i + 1))
        (hq : q ∈ permutationInversions (k i + 1) Fin.revPerm) :
        max c (c' i) < (innerParameter k u i q.1 - innerParameter k u i q.2).re :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hu i) ⟨q, hq⟩
    have hco (q : Fin D.length × Fin D.length) (hq : q ∈ permutationInversions D.length τ) :
        c < (θ u q.1 - θ u q.2).re := by
      rcases q with ⟨a, b⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := (segmentPosition k).surjective a
      obtain ⟨⟨i', j'⟩, rfl⟩ := (segmentPosition k).surjective b
      obtain ⟨rfl, hj⟩ := (mem_segmentReversal_inversions_positions k i i' j j').mp hq
      have hp : (j, j') ∈ permutationInversions (k i + 1) Fin.revPerm :=
        (mem_permutationInversions_iff _ _ _).mpr ⟨hj, Fin.rev_lt_rev.mpr hj⟩
      change c < (segmentFineParameter n k s u _ - segmentFineParameter n k s u _).re
      rw [segmentFineParameter_position, segmentFineParameter_position, add_sub_add_left_eq_sub]
      exact (le_max_left c (c' i)).trans_lt (hinner i (j, j') hp)
    obtain ⟨hdP, hPval⟩ := hc (θ u) hco
    have hI (i : Fin m) := hc' i (innerParameter k u i) fun p hp =>
      (le_max_right c (c' i)).trans_lt (hinner i p hp)
    let A (i : Fin m) := (Q i).value (innerParameter k u i)
    let E (i : Fin C.length) := extendSegmentInnerReversal n k π (innerParameter k u) A i
    let T := extendInnerParameterChange (B := C) (S := R) (segmentInnerData n k π)
      (innerParameter k u₀) (innerParameter k u)
    have hG : slice C s (g u).val z.val = tensorOp T φ :=
      refinedParameterTransport F _ C R (segmentInnerData n k π) s (innerParameter k u₀)
        (innerParameter k u) f z hf
    have hMap (i : Fin C.length) (f : GeneralLinear (C.size i) F → ℂ)
        (hf : f ∈ inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i)) :
        T i f ∈ inducedKFinite (segmentInnerData n k π i) (innerParameter k u i) := by
      change extendInnerParameterChange (B := C) (S := R) (segmentInnerData n k π) (innerParameter k u₀)
        (innerParameter k u) i f ∈ inducedKFinite (segmentInnerData n k π i) (innerParameter k u i)
      rw [extendInnerParameterChange, extendLinear_apply_of_mem _ _ hf]
      exact (changeExponents (R i) (segmentInnerData n k π i) (innerParameter k u₀ i)
        (innerParameter k u i) ⟨f, hf⟩).property
    have hTf : slice C s (g u).val z.val ∈ leviSpan
        (fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u i)) := by
      rw [hG]
      exact tensorOp_mem (B := C) (L := T) hMap hf
    have hint := (segmentReversalSliceIntegral F μ m n k π (innerParameter k u) s A
      (fun i => (hI i).2) (g u).val z hTf).2
    have hRaw : segmentReversalIntegral μ n k (g u).val = ((P.value (θ u)).val (g u)).val := by
      funext x
      have h := (hPval (g u) x).2
      exact h
    rw [hRaw, hG] at hint
    have hcomp (i : Fin C.length) (v : GeneralLinear (C.size i) F → ℂ)
        (hv : v ∈ inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i)) :
        E i (T i v) = ((Q i).den (innerParameter k u i))⁻¹ • L u i v := by
      let v₀ := (⟨v, hv⟩ : inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i))
      let v₁ := changeExponents (R i) (segmentInnerData n k π i) (innerParameter k u₀ i)
        (innerParameter k u i) v₀
      have hT : T i v = v₁.val := extendLinear_apply_of_mem _ _ hv
      rw [hT]
      change extendLinear (inducedKFinite (segmentInnerData n k π i) (innerParameter k u i)) _ v₁.val = _
      dsimp only [L]
      rw [extendLinear_apply, extendInnerReversalNumerator, extendLinear_apply_of_mem _ _ hv]
      rfl
    rw [tensorOp_comp_scaled (B := C)
      (U := fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u₀ i))
      E T (L u) (fun i => ((Q i).den (innerParameter k u i))⁻¹) hcomp hf,
      Finset.prod_inv_distrib] at hint
    have hValue := P.slice_value (θ u) (g u) C s z.val
    rw [hValue] at hint
    apply funext
    intro p
    have hh := congrFun hint p
    have hd : d u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hI i).1
    change (P.den (θ u))⁻¹ * slice C s ((P.num (θ u)).val (g u)).val z.val p =
      (d u)⁻¹ * tensorOp (L u) φ p at hh
    change d u * slice C s ((P.num (θ u)).val (g u)).val z.val p = P.den (θ u) * tensorOp (L u) φ p
    have hp : P.den (θ u) ≠ 0 := hdP
    exact clear_scalar_denominators hp hd hh
  intro u
  funext p
  let left (u : SegmentInnerParameters k) := d u * slice C s ((P.num (θ u)).val (g u)).val z.val p
  let right (u : SegmentInnerParameters k) := P.den (θ u) * tensorOp (L u) φ p
  have hθ : Differentiable ℂ θ := by
    apply differentiable_pi.mpr
    intro j
    exact (differentiable_const _).add (differentiable_apply ((segmentPosition k).symm j))
  have hl : Differentiable ℂ left := by
    have hd : Differentiable ℂ d := by
      change Differentiable ℂ fun u : SegmentInnerParameters k => ∏ i, (Q i).den (innerParameter k u i)
      apply differentiable_finset_product (Finset.univ : Finset (Fin m))
      intro i _
      exact (Q i).den_differentiable.comp
        (differentiable_pi.mpr fun j => differentiable_apply (⟨i, j⟩ : Σ l, Fin (k l + 1)))
    have hn := P.differentiable_num_eval_changeExponents (by
      exact differentiable_pi.mpr fun j => differentiable_apply (τ.symm j)) (θ u₀) f
      (C.leviEmbedding F p * z.val)
    exact hd.mul ((differentiable_const _).mul (hn.comp hθ))
  have hr : Differentiable ℂ right := (P.den_differentiable.comp hθ).mul
    (differentiable_innerNumerator_tensor n k π Q u₀ p hf)
  have hzero : (fun u => left u - right u) = 0 := eq_zero_of_eventuallyEq_zero (hl.sub hr)
    (Filter.eventually_of_mem (hU.mem_nhds hUTest) fun u hu => sub_eq_zero.mpr (congrFun (hOn u hu) p))
  exact sub_eq_zero.mp (congrFun hzero u)

end Langlands.NormalizedIntertwining.Archimedean
