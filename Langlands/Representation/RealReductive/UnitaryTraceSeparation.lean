import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.OperatorTraceStrongContinuity
import Langlands.Representation.RealReductive.LanglandsClassification.UnitaryRepresentationsCommonCoefficient

/-! # Separation of traces of inequivalent unitary representations -/

set_option autoImplicit false

noncomputable section

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap Langlands.Analysis.OperatorIdeals

namespace Langlands.RealReductive.HilbertRepresentation

open private unitaryAction action_mul_apply isometryEquiv_of_intertwiner
  from Langlands.Representation.RealReductive.LanglandsClassification.UnitaryRepresentationsCommonCoefficient

universe u v i j

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The coordinatewise action of a group element on the Hilbert direct sum
of a family of unitary representations. -/
def lpUnitaryAction {ι : Type i} (π : ι → HilbertRepresentation.{u, v} G)
    (hu : ∀ a, (π a).IsUnitary) (g : G) :
    lp (fun a => (π a).Space) 2 ≃ₗᵢ[ℂ] lp (fun a => (π a).Space) 2 := by
  let action (g : G) (x : lp (fun a => (π a).Space) 2) : lp (fun a => (π a).Space) 2 :=
    ⟨fun a => (π a).action g (x a), by
      have hn (a : ι) : ‖(π a).action g (x a)‖ = ‖x a‖ :=
        (unitaryAction (π a) (hu a) g).norm_map _
      apply memℓp_gen
      simp_rw [hn]
      exact (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)⟩
  refine
    { toLinearEquiv :=
        { toFun := action g
          invFun := action g⁻¹
          left_inv := fun x => by
            ext a
            change (π a).action g⁻¹ ((π a).action g (x a)) = x a
            rw [action_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self]
          right_inv := fun x => by
            ext a
            change (π a).action g ((π a).action g⁻¹ (x a)) = x a
            rw [action_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
          map_add' := fun x y => by
            ext a
            exact map_add ((π a).action g) (x a) (y a)
          map_smul' := fun c x => by
            ext a
            exact map_smul ((π a).action g) c (x a) }
      norm_map' := fun x => ?_ }
  · change ‖action g x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 2
    exact tsum_congr fun a => hu a g (x a) (x a)

/-- Evaluation of the direct-sum action at one coordinate. -/
theorem lpUnitaryAction_apply_apply {ι : Type i} (π : ι → HilbertRepresentation.{u, v} G)
    (hu : ∀ a, (π a).IsUnitary) (g : G) (x : lp (fun a => (π a).Space) 2) (a : ι) :
    lpUnitaryAction π hu g x a = (π a).action g (x a) := rfl

private theorem lpUnitaryAction_single {ι : Type i} [DecidableEq ι]
    (π : ι → HilbertRepresentation.{u, v} G) (hu : ∀ a, (π a).IsUnitary)
    (g : G) (a : ι) (x : (π a).Space) :
    lpUnitaryAction π hu g (lp.single 2 a x) = lp.single 2 a ((π a).action g x) := by
  ext b
  rw [lpUnitaryAction_apply_apply]
  by_cases hab : b = a
  · subst b
    simp
  · simp only [lp.single_apply, Pi.single_eq_of_ne hab, map_zero]

/-- In a square-summable family of matrix coefficients from inequivalent
irreducible unitary representations, a zero sum stays zero on one isotypic
block. There may be any number of copies of each representation. -/
theorem tsum_matrixCoefficient_block_eq_zero {ι : Type i} {κ : Type j} [DecidableEq κ]
    (q : ι → κ) (π : κ → HilbertRepresentation.{u, v} G)
    (hu : ∀ a, (π a).IsUnitary) (hirr : ∀ a, (π a).IsIrreducible)
    (hsep : ∀ a b, a ≠ b → ¬ (π a).IsEquivalent (π b))
    (x z : lp (fun a => (π (q a)).Space) 2)
    (h : ∀ g : G, (∑' a, ⟪z a, (π (q a)).action g (x a)⟫_ℂ) = 0)
    (c : κ) (g : G) :
    (∑' a, if q a = c then ⟪z a, (π (q a)).action g (x a)⟫_ℂ else 0) = 0 := by
  classical
  let E := lp (fun a => (π (q a)).Space) 2
  let U := lpUnitaryAction (π ∘ q) (fun a => hu (q a))
  let V : Submodule ℂ E := Submodule.span ℂ (Set.range fun g => U g x)
  let W := V.topologicalClosure
  let : CompleteSpace W := V.isClosed_topologicalClosure.completeSpace_coe
  have hUV (g : G) : V.map (U g).toLinearEquiv.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have he : U g (U k x) = U (g * k) x := by
      ext a
      exact action_mul_apply (π (q a)) g k (x a)
    change U g (U k x) ∈ V
    rw [he]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hUWle (g : G) : W.map (U g).toLinearEquiv.toLinearMap ≤ W :=
    (V.topologicalClosure_map (U g).toContinuousLinearEquiv.toContinuousLinearMap).trans
      (Submodule.topologicalClosure_mono (hUV g))
  have hUW (g : G) : W.map (U g).toLinearEquiv.toLinearMap = W := by
    refine le_antisymm (hUWle g) (fun y hy => ?_)
    refine ⟨U g⁻¹ y, hUWle g⁻¹ ⟨y, hy, rfl⟩, ?_⟩
    ext a
    change (π (q a)).action g ((π (q a)).action g⁻¹ (y a)) = y a
    rw [action_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
  have hPU (g : G) (y : E) : W.starProjection (U g y) = U g (W.starProjection y) := by
    simpa only [hUW g, LinearIsometryEquiv.symm_apply_apply]
      using Submodule.starProjection_map_apply (U g) W (U g y)
  let gap (a b : ι) : (π (q a)).Space →L[ℂ] (π (q b)).Space :=
    (lp.evalCLM ℂ _ 2 b).comp (W.starProjection.comp (lp.singleContinuousLinearMap ℂ _ 2 a))
  have hgap (a b : ι) (hab : q a ≠ q b) : gap a b = 0 := by
    by_contra ht
    have hg (g : G) (y : (π (q a)).Space) :
        gap a b ((π (q a)).action g y) = (π (q b)).action g (gap a b y) := by
      have hsingle : (lp.single 2 a ((π (q a)).action g y) : E) = U g (lp.single 2 a y) :=
        (lpUnitaryAction_single (π ∘ q) (fun a => hu (q a)) g a y).symm
      exact congrArg (fun t : E => t b) ((congrArg W.starProjection hsingle).trans (hPU g _))
    obtain ⟨e, he⟩ := isometryEquiv_of_intertwiner (hu (q a)) (hu (q b))
      (hirr (q a)) (hirr (q b)) (gap a b) ht hg
    exact hsep (q a) (q b) hab ⟨e.toContinuousLinearEquiv, he⟩
  have hzero (a b : ι) (hab : q a ≠ q b) (y : (π (q a)).Space) :
      (W.starProjection (lp.single 2 a y)) b = 0 := DFunLike.congr_fun (hgap a b hab) y
  let block (y : E) : E := ⟨fun a => if q a = c then y a else 0, by
    apply memℓp_gen
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun a => ?_)
      ((lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
    split_ifs with ha
    · exact le_rfl
    · rw [norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)]
      positivity⟩
  have hblock (y : E) (b : ι) :
      (block y) b = if q b = c then y b else 0 := rfl
  have hproj (y : E) (b : ι) :
      (W.starProjection y) b = ∑' a, (W.starProjection (lp.single 2 a (y a))) b := by
    let T : E →L[ℂ] (π (q b)).Space := (lp.evalCLM ℂ _ 2 b).comp W.starProjection
    exact (((lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y).map T T.continuous).tsum_eq).symm
  have hPW (y : E) : W.starProjection (block y) = block (W.starProjection y) := by
    ext b
    rw [hproj (block y), hblock]
    by_cases hb : q b = c
    · rw [ite_eq_left hb, hproj y]
      refine tsum_congr fun a => ?_
      rw [hblock]
      by_cases ha : q a = c
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha, lp.single_zero, map_zero, lp.coeFn_zero, Pi.zero_apply]
        exact (hzero a b (fun hab => ha (hab.trans hb)) (y a)).symm
    · rw [ite_eq_right hb]
      calc
        _ = ∑' _ : ι, (0 : (π (q b)).Space) := by
          refine tsum_congr fun a => ?_
          rw [hblock]
          by_cases ha : q a = c
          · rw [ite_eq_left ha]
            exact hzero a b (fun hab => hb (hab.symm.trans ha)) (y a)
          · rw [ite_eq_right ha, lp.single_zero, map_zero, lp.coeFn_zero, Pi.zero_apply]
        _ = 0 := tsum_zero
  have hz : z ∈ Wᗮ := by
    change z ∈ V.topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    have hV : V ≤ LinearMap.ker (innerSL ℂ z).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      exact h s
    exact (V.mem_orthogonal' z).mpr fun y hy => hV hy
  have hgW : U g x ∈ W := V.le_topologicalClosure (Submodule.subset_span ⟨_, rfl⟩)
  have hBgW : block (U g x) ∈ W := by
    rw [← W.starProjection_eq_self_iff]
    rw [hPW, W.starProjection_eq_self_iff.mpr hgW]
  have hinner := (W.mem_orthogonal' z).mp hz _ hBgW
  rw [lp.inner_eq_tsum] at hinner
  convert hinner using 1
  apply tsum_congr
  intro a
  rw [hblock]
  split_ifs <;> simp [U, lpUnitaryAction_apply_apply]

private theorem traceClass_coefficient_expansion
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsTraceClass B) :
    ∃ (I : Type v) (x z : I → H),
      Summable (fun i => ‖x i‖ ^ 2) ∧ Summable (fun i => ‖z i‖ ^ 2) ∧
      ∀ C : H →L[ℂ] H, operatorTrace (C.comp B) = ∑' i, ⟪z i, C (x i)⟫_ℂ := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := traceClassFactorization H B hB
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ H
  have hs (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
      Summable (fun i => ‖T (b i)‖ ^ 2) := by
    obtain ⟨J, d, hd⟩ := hT
    exact (hilbertSchmidtBasisIndependence H H J I T d b).1.mp hd
  refine ⟨I, fun i => X (b i), fun i => Y.adjoint (b i),
    hs X hX, hs Y.adjoint (isHilbertSchmidt_adjoint Y hY), fun C => ?_⟩
  have hCX := isHilbertSchmidt_postcomp X C hX
  have hcyc := hilbertSchmidtProductTrace H H I I (C.comp X) Y b b hCX hY
  have hcomp := hilbertSchmidtProductTraceClass H H Y (C.comp X) hY hCX
  change operatorTrace ((C.comp X).comp Y) = _
  rw [(operatorTraceBasis H _ I b hcomp).2, ← hcyc.2.2]
  simp only [traceIn, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 600000 in
/-- In a relation among the translated traces of finitely many pairwise
inequivalent irreducible unitary representations, each translated trace
vanishes separately. The fixed operators in the trace pairing are trace class. -/
theorem operatorTrace_comp_eq_zero_of_sum_eq_zero {κ : Type j} [Fintype κ]
    (π : κ → HilbertRepresentation.{u, v} G)
    (hu : ∀ a, (π a).IsUnitary) (hirr : ∀ a, (π a).IsIrreducible)
    (hsep : ∀ a b, a ≠ b → ¬ (π a).IsEquivalent (π b))
    (B : ∀ a, (π a).Space →L[ℂ] (π a).Space) (hB : ∀ a, IsTraceClass (B a))
    (h : ∀ g : G, (∑ a, operatorTrace (((π a).action g).comp (B a))) = 0)
    (c : κ) (g : G) : operatorTrace (((π c).action g).comp (B c)) = 0 := by
  classical
  choose I x z hx hz htrace using fun a => traceClass_coefficient_expansion (B a) (hB a)
  let E := lp (fun p : Sigma I => (π p.1).Space) 2
  have hmem (y : ∀ a, I a → (π a).Space) (hy : ∀ a, Summable (fun i => ‖y a i‖ ^ 2)) :
      Memℓp (fun p : Sigma I => y p.1 p.2) 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_sigma_of_nonneg (f := fun p : Sigma I => ‖y p.1 p.2‖ ^ 2)
      (fun p => sq_nonneg ‖y p.1 p.2‖)).mpr ⟨hy, Summable.of_finite⟩
  let X : E := ⟨fun p => x p.1 p.2, hmem x hx⟩
  let Z : E := ⟨fun p => z p.1 p.2, hmem z hz⟩
  let d (s : G) (p : Sigma I) := ⟪z p.1 p.2, (π p.1).action s (x p.1 p.2)⟫_ℂ
  have hs (s : G) : Summable (d s) :=
    lp.summable_inner Z (lpUnitaryAction (π ∘ Sigma.fst) (fun p => hu p.1) s X)
  have hd (s : G) (a : κ) : Summable (fun i => d s ⟨a, i⟩) := by
    exact (hs s).comp_injective (sigma_mk_injective : Function.Injective (Sigma.mk a))
  have hall (s : G) : (∑' p, d s p) = 0 := by
    rw [(hs s).tsum_sigma' (hd s), tsum_fintype]
    exact (Finset.sum_congr rfl (fun a _ => (htrace a ((π a).action s)).symm)).trans (h s)
  have hc : (∑' p, if p.1 = c then d g p else 0) = 0 :=
    tsum_matrixCoefficient_block_eq_zero Sigma.fst π hu hirr hsep X Z hall c g
  have hsc : Summable (fun p => if p.1 = c then d g p else 0) :=
    (hs g).indicator {p | p.1 = c}
  have hdc (a : κ) : Summable (fun i : I a => if a = c then d g ⟨a, i⟩ else 0) := by
    split_ifs with ha
    · exact hd g a
    · exact summable_zero
  rw [hsc.tsum_sigma' hdc, tsum_fintype] at hc
  have hsum (a : κ) :
      (∑' i : I a, if a = c then d g ⟨a, i⟩ else 0) =
        if a = c then operatorTrace (((π a).action g).comp (B a)) else 0 := by
    split_ifs with ha
    · exact (htrace a ((π a).action g)).symm
    · exact tsum_zero
  simpa only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hc

end Langlands.RealReductive.HilbertRepresentation
