import Langlands.Covering.KazhdanPatterson.KPFixedCentreSquareClass
import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Square tests from operator traces on unitary representations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped InnerProductSpace

variable {G I T : Type} [Group G] [AddCommGroup T] [Module ℂ T]
  {H : I → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
  (σ : ∀ i, G →* (H i →L[ℂ] H i)) (A : ∀ i, T →ₗ[ℂ] (H i →L[ℂ] H i))

/-- Properties of the integrated tests used to realize square norms. -/
structure IsKPSquareOperatorFamily : Prop where
  unitary : ∀ i g x y, ⟪σ i g x, σ i g y⟫_ℂ = ⟪x, y⟫_ℂ
  irreducible : ∀ i, IsTopologicallyIrreducible (σ i)
  nonzero : ∀ i, A i ≠ 0
  translate : ∀ g t, ∃ s, ∀ i, A i s = (σ i g).comp (A i t)
  intertwine : ∀ i j (B : H i →L[ℂ] H j), (∀ g x, B (σ i g x) = σ j g (B x)) →
    ∀ t, B.comp (A i t) = (A j t).comp B
  traceClass : ∀ i t, IsTraceClass ((A i t).adjoint.comp (A i t))

variable {σ A}

private theorem scalar_products {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (B : E →L[ℂ] F) (hb : B ≠ 0) {a b : ℂ}
    (ha : B.adjoint.comp B = a • ContinuousLinearMap.id ℂ E)
    (hc : B.comp B.adjoint = b • ContinuousLinearMap.id ℂ F) : a ≠ 0 ∧ b = a := by
  have h : b • B = a • B := calc
    _ = (B.comp B.adjoint).comp B := by rw [hc]; ext x; rfl
    _ = B.comp (B.adjoint.comp B) := rfl
    _ = _ := by rw [ha]; ext x; exact map_smul B a x
  refine ⟨?_, smul_left_injective ℂ hb h⟩
  intro hz
  have hn := B.norm_adjoint_comp_self
  rw [ha, hz, zero_smul, norm_zero] at hn
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr hb)) hn.symm

private theorem IsKPSquareOperatorFamily.trace_eq (h : IsKPSquareOperatorFamily σ A)
    (i j : I) (B : H i →L[ℂ] H j) (hb : B ≠ 0)
    (he : ∀ g x, B (σ i g x) = σ j g (B x)) (t : T) :
    operatorTrace ((A i t).adjoint.comp (A i t)) =
      operatorTrace ((A j t).adjoint.comp (A j t)) := by
  have he' (g : G) (x : H j) : B.adjoint (σ j g x) = σ i g (B.adjoint x) :=
    adjoint_mem_boundedIntertwiners (σ i) (σ j) (h.unitary i) (h.unitary j) ⟨B, he⟩ g x
  obtain ⟨a, ha⟩ := exists_eq_scalar_of_unitary_commute (σ i) (h.unitary i) (h.irreducible i)
    (B.adjoint.comp B) (fun g => ContinuousLinearMap.ext fun x => by
      change B.adjoint (B (σ i g x)) = σ i g (B.adjoint (B x))
      rw [he, he'])
  obtain ⟨b, hc⟩ := exists_eq_scalar_of_unitary_commute (σ j) (h.unitary j) (h.irreducible j)
    (B.comp B.adjoint) (fun g => ContinuousLinearMap.ext fun x => by
      change B (B.adjoint (σ j g x)) = σ j g (B (B.adjoint x))
      rw [he', he])
  obtain ⟨hne, heq⟩ := scalar_products B hb ha hc
  subst b
  have hadj := congrArg ContinuousLinearMap.adjoint (h.intertwine j i B.adjoint he' t)
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hadj
  have left : (B.comp ((A i t).adjoint.comp (A i t))).comp B.adjoint =
      a • ((A j t).adjoint.comp (A j t)) := by
    rw [← ContinuousLinearMap.comp_assoc, ← hadj]
    change (A j t).adjoint.comp (((B.comp (A i t))).comp B.adjoint) = _
    rw [h.intertwine i j B he t, ContinuousLinearMap.comp_assoc, hc]
    ext x
    simp
  have right : ((A i t).adjoint.comp (A i t)).comp (B.adjoint.comp B) =
      a • ((A i t).adjoint.comp (A i t)) := by rw [ha]; ext x; simp
  have hx := (operatorTraceCyclicity _ _ _ B B.adjoint (h.traceClass i t)).2.2
  rw [left, right, operatorTrace_smul _ _ (h.traceClass j t),
    operatorTrace_smul _ _ (h.traceClass i t)] at hx
  exact mul_left_cancel₀ hne hx.symm

private theorem trace_adjoint_comp_self
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {κ : Type} (b : HilbertBasis κ ℂ E) (T : E →L[ℂ] E)
    (ht : IsTraceClass (T.adjoint.comp T)) :
    Summable (fun i => ‖T (b i)‖ ^ 2) ∧
      operatorTrace (T.adjoint.comp T) = ((∑' i, ‖T (b i)‖ ^ 2 : ℝ) : ℂ) := by
  have hdiag (i : κ) : ⟪b i, (T.adjoint.comp T) (b i)⟫_ℂ = (‖T (b i)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hnonneg (i : κ) : 0 ≤ ‖T (b i)‖ ^ 2 := sq_nonneg _
  obtain ⟨hs, ht'⟩ := operatorTraceBasis E _ κ b ht
  simp only [hdiag, Complex.norm_real, Real.norm_of_nonneg (hnonneg _)] at hs
  refine ⟨hs, ?_⟩
  rw [ht', traceIn, Complex.ofReal_tsum]
  exact tsum_congr hdiag

/-- The trace of the adjoint product is a square system for the common tests. -/
theorem IsKPSquareOperatorFamily.squareSystem (h : IsKPSquareOperatorFamily σ A) :
    IsKPSquareSystem (fun i t => operatorTrace ((A i t).adjoint.comp (A i t))) := by
  classical
  choose κ b _ using fun i => exists_hilbertBasis ℂ (H i)
  have hs (i : I) (t : T) := trace_adjoint_comp_self (b i) (A i t) (h.traceClass i t)
  let u (i : I) : T →ₗ[ℂ] lp (fun _ : κ i => H i) 2 :=
    { toFun t := ⟨fun k => A i t (b i k), memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hs i t).1)⟩
      map_add' t s := lp.ext (funext fun k => by
        change A i (t + s) (b i k) = A i t (b i k) + A i s (b i k)
        rw [map_add]; rfl)
      map_smul' c t := lp.ext (funext fun k => by
        change A i (c • t) (b i k) = c • A i t (b i k)
        rw [map_smul]; rfl) }
  refine ⟨G, inferInstance, inferInstance, inferInstance, H, inferInstance, inferInstance,
    inferInstance, σ, (fun i => ↥(κ i)), u, ?_, ?_, ?_, ?_, fun i j B hb he => funext (h.trace_eq i j B hb he)⟩
  · intro i g x
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), h.unitary]
  · intro g t
    obtain ⟨s, hs⟩ := h.translate g t
    refine ⟨s, fun i k => ?_⟩
    change A i s (b i k) = σ i g (A i t (b i k))
    rw [hs]; rfl
  · intro i hz
    apply h.nonzero i
    refine LinearMap.ext fun t => ContinuousLinearMap.ext fun x => ?_
    have hb (k : κ i) : A i t (b i k) = 0 := by
      change u i t k = 0
      rw [hz]; rfl
    have hx := ((b i).hasSum_repr x).mapL (A i t)
    simp only [map_smul, hb, smul_zero] at hx
    exact hx.unique hasSum_zero
  · intro i t
    have hn := lp.norm_rpow_eq_tsum (by norm_num) (u i t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    dsimp only
    rw [(hs i t).2, ← Complex.ofReal_pow, hn]
    rfl

end Langlands.KazhdanPatterson
