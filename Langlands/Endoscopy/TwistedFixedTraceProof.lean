import Langlands.Endoscopy.TwistedFixedTrace
import Langlands.TraceFormula.L2Factorization.MultiplicityTensorEvaluation
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # Trace of a twisted test on one fixed isotypic component -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Endoscopy.TwistedDiscrete

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Reverse an algebraic factorization of a bounded operator. The auxiliary Hilbert
space is the range of `i` in `V`. -/
private theorem traceThroughFinite {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] (D : V →L[ℂ] V) (p : V →ₗ[ℂ] F) (i : F →ₗ[ℂ] V)
    (h : ∀ x, D x = i (p x)) :
    IsTraceClass D ∧ operatorTrace D = LinearMap.trace ℂ F (p ∘ₗ i) := by
  have : CompleteSpace i.range := FiniteDimensional.complete ℂ i.range
  let q := D.codRestrict i.range (fun x => ⟨p x, (h x).symm⟩)
  obtain ⟨hc, ht⟩ := operatorTrace_finite_compression i.range.subtypeL q
  refine ⟨hc, ht.trans ?_⟩
  rw [operatorTrace_eq_linearMap_trace]
  have he : (q ∘L i.range.subtypeL).toLinearMap =
      i.rangeRestrict ∘ₗ p ∘ₗ i.range.subtype := by
    exact LinearMap.ext fun x => Subtype.ext (h x)
  rw [he, LinearMap.trace_comp_comm']
  rfl

/-- In tensor coordinates, the first factor of the operator lands in a finite stage.
After cyclic permutation, both factors have ordinary linear traces. -/
private theorem traceOnTensor {W M S : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    (e : W ⊗[ℂ] M ≃ₗ[ℂ] V) (D : V →L[ℂ] V) (j : S →ₗ[ℂ] W)
    (F : W →ₗ[ℂ] S) (B : Module.End ℂ M)
    (h : ∀ w m, D (e (w ⊗ₜ m)) = e (j (F w) ⊗ₜ B m)) :
    IsTraceClass D ∧ operatorTrace D =
      LinearMap.trace ℂ S (F ∘ₗ j) * LinearMap.trace ℂ M B := by
  let p := TensorProduct.map F B ∘ₗ e.symm.toLinearMap
  let i := e.toLinearMap ∘ₗ TensorProduct.map j (LinearMap.id (M := M))
  have hD : ∀ x, D x = i (p x) := by
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    induction z using TensorProduct.inductionOn with
    | tmul w m =>
      simp only [p, i, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, h]
    | add x y hx hy => simp only [map_add, hx, hy]
  have he : p ∘ₗ i = TensorProduct.map (F ∘ₗ j) B := by
    ext w m
    change TensorProduct.map F B (e.symm (e (j w ⊗ₜ m))) = F (j w) ⊗ₜ B m
    rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rw [← LinearMap.trace_tensorProduct', ← he]
  exact traceThroughFinite D p i hD

end Trace

section Evaluation

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (E W : Submodule ℂ H)
  [CompleteSpace E] [CompleteSpace W] (hW : IsIrreducibleInvariantSubspace π W)

/-- Use the space of intertwiners itself as the second factor. -/
private theorem existsEvaluation (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    [FiniteDimensional ℂ (intertwiners π E W hW.2.2.1)]
    (hd : (Submodule.span ℂ (values π E W hW.2.2.1)).topologicalClosure = E) :
    ∃ e : W ⊗[ℂ] (intertwiners π E W hW.2.2.1) ≃ₗ[ℂ] E,
      ∀ (w : W) (T : intertwiners π E W hW.2.2.1), (e (w ⊗ₜ T) : H) = T.val w := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.1
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  let w₀ := (‖x‖ : ℂ)⁻¹ • x
  have hw₀ : ‖w₀‖ = 1 := by
    unfold w₀
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let l :=
    (Langlands.TraceFormula.L2Factorization.lift π E W hW.2.2.1 hπ hW.2.2.2 w₀ hw₀).toLinearEquiv
  have : FiniteDimensional ℂ (multiplicitySpace π E W hW.2.2.1 hπ hW.2.2.2 w₀ hw₀) :=
    inferInstance
  let a := multiplicityTensorEquiv π E W hW.2.2.1 hπ hW.2.2.2 w₀ hw₀ hd
  refine ⟨(TensorProduct.congr (LinearEquiv.refl ℂ W) l.symm).trans a, ?_⟩
  intro w T
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change (l (l.symm T)).val w = T.val w
  rw [LinearEquiv.apply_symm_apply]

omit [CompleteSpace E] in
/-- Extend `T` by orthogonal projection to pass it through the ambient integral. -/
private theorem integratedEval [MeasurableSpace G] (μ : Measure G)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
    (f : G → ℂ) (hf : Integrable f μ) (T : intertwiners π E W hW.2.2.1) (w : W) :
    let X := integratedIsometricAction μ π hn hm f hf
    X (T.val w) = T.val (W.orthogonalProjectionOnto (X w)) := by
  let R := T.val ∘L W.orthogonalProjectionOnto
  change (∫ g, f g • π g (T.val w) ∂μ) = R (∫ g, f g • π g (w : H) ∂μ)
  rw [← R.integral_comp_comm (isometricActionIntegrand_integrable μ π hn hm f hf w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f g • π g (T.val w) = R (f g • π g w)
  rw [map_smul, ← T.property.2 g w]
  change _ = f g • T.val (W.orthogonalProjectionOnto (restrictAction π W hW.2.2.1 g w : H))
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

omit [CompleteSpace H] [CompleteSpace E] [CompleteSpace W] in
/-- The two covariance identities give the same character factor when tested at `A w`. -/
private theorem existsMultiplicityAction (θ : G ≃* G) (ω : G →* Circle)
    (U : H ≃ₗᵢ[ℂ] H) (A : W ≃ₗᵢ[ℂ] W)
    (hU : ∀ g x, π (θ g) (U x) = (ω g : ℂ) • U (π g x))
    (hE : ∀ x ∈ E, U x ∈ E)
    (hA : ∀ g w, restrictAction π W hW.2.2.1 (θ g) (A w) =
      (ω g : ℂ) • A (restrictAction π W hW.2.2.1 g w)) :
    let M := intertwiners π E W hW.2.2.1
    ∃ B : Module.End ℂ M, ∀ (T : M) w, (B T).val w = U (T.val (A.symm w)) := by
  intro M
  let R (T : M) : W →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    T.val ∘L A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hR (T : M) (w : W) : R T (A w) = U (T.val w) := by
    change U (T.val (A.symm (A w))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hmem (T : M) : R T ∈ M := by
    refine ⟨fun w => hE _ (T.property.1 (A.symm w)), ?_⟩
    intro g w
    obtain ⟨g, rfl⟩ := θ.surjective g
    obtain ⟨w, rfl⟩ := A.surjective w
    change R T (restrictAction π W hW.2.2.1 (θ g) (A w)) = π (θ g) (R T (A w))
    rw [hA, map_smul, hR, hR, hU, T.property.2 g w]
  refine ⟨{ toFun := fun T => ⟨R T, hmem T⟩
            map_add' := ?_
            map_smul' := ?_ }, fun _ _ => rfl⟩
  · intro T T'
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    exact map_add U (T.val (A.symm w)) (T'.val (A.symm w))
  · intro c T
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    exact map_smul U c (T.val (A.symm w))

end Evaluation

universe u v

set_option maxHeartbeats 800000 in
/-- A twisted test with finite-dimensional image on the model gives a trace-class operator on
its finite-multiplicity component, with the two reciprocal normalizations cancelling. -/
theorem fixedTrace : FixedTraceStatement.{u, v} := by
  intro G _ _ H _ _ _ μ π hπ hn hm f hf E W _ _ hW M ρ X XW hd hM S hfin hS τ
  obtain ⟨e, he⟩ := existsEvaluation π E W hW hπ hd
  have hX (T : M) (w : W) : E.orthogonalProjectionOnto (X (T.val w)) = e (XW w ⊗ₜ T) := by
    have h : X (T.val w) = T.val (XW w) := integratedEval π E W hW μ hn hm f hf T w
    rw [h, ← he]
    exact E.orthogonalProjectionOnto_mem_subspace_eq_self _
  have compute (Y : H →L[ℂ] H) (L : Module.End ℂ W) (B : Module.End ℂ M)
      (h : ∀ (T : M) w, (B T).val (L w) = Y (T.val w)) :
      let D := E.orthogonalProjectionOnto ∘L X ∘L Y ∘L E.subtypeL
      IsTraceClass D ∧ operatorTrace D = τ L * LinearMap.trace ℂ M B := by
    intro D
    refine traceOnTensor (W := W) (M := M) (S := S) e D S.subtype
      ((XW.toLinearMap.codRestrict S hS) ∘ₗ L) B ?_
    intro w T
    change E.orthogonalProjectionOnto (X (Y (e (w ⊗ₜ T) : H))) = e (XW (L w) ⊗ₜ B T)
    rw [he, ← h, hX]
  constructor
  · intro θ ω U A hU hE hA D
    obtain ⟨B, hB⟩ := existsMultiplicityAction π E W hW θ ω U A hU hE hA
    have hBA (T : M) (w : W) : (B T).val (A w) = U (T.val w) := by
      rw [hB, LinearIsometryEquiv.symm_apply_apply]
    let Y := U.toContinuousLinearEquiv.toContinuousLinearMap
    let L := A.toLinearEquiv.toLinearMap
    obtain ⟨hc, ht⟩ := compute Y L B hBA
    refine ⟨hc, B, hB, ht, ?_⟩
    intro c hc
    have hscaled (T : M) (w : W) : ((c⁻¹ • B) T).val (c • A w) = U (T.val w) := by
      change c⁻¹ • (B T).val (c • A w) = _
      rw [map_smul, inv_smul_smul₀ hc, hBA]
    exact ⟨hscaled, (compute Y (c • L) (c⁻¹ • B) hscaled).2⟩
  · intro D
    obtain ⟨hc, ht⟩ := compute (ContinuousLinearMap.id ℂ H) LinearMap.id LinearMap.id
      (fun _ _ => rfl)
    have : Module.Free ℂ M := Module.Free.of_divisionRing ℂ M
    exact ⟨hc, ht.trans (congrArg (τ LinearMap.id * ·) (LinearMap.trace_id ℂ M))⟩

end Langlands.Endoscopy.TwistedDiscrete
