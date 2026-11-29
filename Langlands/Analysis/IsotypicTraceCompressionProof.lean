import Langlands.Analysis.IsotypicTraceCompressionStatement
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TracialFiniteness
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Trace compression in a Hilbert multiplicity space -/

noncomputable section

universe uG uH uE

namespace Langlands.Analysis.OperatorIdeals

open Langlands.Archimedean

private theorem apply_eq_zero_of_basis {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (D : E →L[ℂ] F) (hD : ∀ i, D (b i) = 0) (x : E) : D x = 0 := by
  have hle : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ D.ker := by
    apply Submodule.topologicalClosure_minimal _ _ D.isClosed_ker
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hD i)
  rw [b.dense_span] at hle
  exact hle (Submodule.mem_top (x := x))

/-- A fixed projection extracts the multiplicity trace of all trace-class products with
nonzero local operator. -/
theorem isotypicTraceCompression : IsotypicTraceCompressionStatement.{uG, uH, uE} := by
  classical
  intro G _ H _ _ _ E _ _ _ σ π hσ hπ hirr hspan
  let M := boundedIntertwiners σ π
  let : Nontrivial H := hirr.1
  obtain ⟨v, hv⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  have hSchur (D : boundedIntertwiners σ σ) : ∃ c : ℂ, D.val = c • ContinuousLinearMap.id ℂ H :=
    exists_eq_scalar_of_unitary_commute σ hσ hirr D.val
      (fun g => ContinuousLinearMap.ext fun x => D.property g x)
  let I := boundedIntertwinerEvaluationIsometry σ π hσ hπ hSchur v hv
  let R := LinearMap.range I.toLinearMap
  let : CompleteSpace M := (isClosed_boundedIntertwiners σ π).completeSpace_coe
  let : CompleteSpace R := I.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  let e : M ≃ₗᵢ[ℂ] R := I.equivRange
  let J (x : H) : R →L[ℂ] E :=
    (boundedIntertwinerEval σ π x).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hJ (x : H) (r : R) : J x r = (e.symm r).val x := rfl
  have hJv (r : R) : J v r = (r : E) :=
    congrArg Subtype.val (e.apply_symm_apply r)
  have hinner (x y : H) (r s : R) :
      inner ℂ (J x r) (J y s) = inner ℂ x y * inner ℂ r s := by
    let D := e.symm r
    let T := e.symm s
    have hD := adjoint_mem_boundedIntertwiners σ π hσ hπ D
    let Z : boundedIntertwiners σ σ := ⟨D.val.adjoint.comp T.val, fun g z => by
      change D.val.adjoint (T.val (σ g z)) = σ g (D.val.adjoint (T.val z))
      rw [T.property]
      exact hD g _⟩
    obtain ⟨c, hc⟩ := hSchur Z
    have hgram (x y : H) : inner ℂ (J x r) (J y s) = c * inner ℂ x y := by
      change inner ℂ (D.val x) (T.val y) = _
      rw [← D.val.adjoint_inner_right]
      change inner ℂ x (Z.val y) = _
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    have hs : inner ℂ r s = c := by
      have h := hgram v v
      rw [hJv, hJv, hvv, mul_one] at h
      exact h
    rw [hgram, hs, mul_comm]
  have hpres (Y : E →L[ℂ] E) (hY : ∀ g, Commute Y (π g)) (z : E) (hz : z ∈ R) : Y z ∈ R := by
    obtain ⟨T, rfl⟩ := hz
    refine ⟨⟨Y.comp T.val, ?_⟩, rfl⟩
    intro g x
    change Y (T.val (σ g x)) = π g (Y (T.val x))
    rw [T.property]
    exact congrArg (fun B : E →L[ℂ] E => B (T.val x)) (hY g).eq
  have hcomm (Y : E →L[ℂ] E) (hY : ∀ g, Commute Y (π g)) : Commute R.starProjection Y := by
    have hYstar := adjoint_mem_boundedIntertwiners π π hπ hπ
      ⟨Y, fun g x => congrArg (fun B : E →L[ℂ] E => B x) (hY g).eq⟩
    exact (show Commute Y R.starProjection from
      Langlands.Analysis.commute_starProjection_of_invariant R Y (hpres Y hY)
        (hpres (star Y) (fun g => ContinuousLinearMap.ext fun x => hYstar g x))).symm
  refine ⟨R.starProjection, hcomm, fun A X hX => ⟨?_, ?_⟩⟩
  · intro h0
    have hker : (Submodule.span ℂ {z : E | ∃ (T : M) (x : H), z = T.val x}).topologicalClosure
        ≤ X.ker := by
      apply Submodule.topologicalClosure_minimal _ _ X.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨T, x, rfl⟩
      change X (T.val x) = 0
      rw [hX, h0, zero_apply, map_zero]
    rw [hspan] at hker
    exact ContinuousLinearMap.ext fun z => hker (Submodule.mem_top (x := z))
  intro Y hY hA0 hA hXY
  let B : R →L[ℂ] R := (Y.comp R.subtypeL).codRestrict R fun r => hpres Y hY r r.2
  have hB (r : R) : (B r : E) = Y r := rfl
  have hYJ (x : H) (r : R) : Y (J x r) = J x (B r) := by
    let T := e.symm r
    let U : M := ⟨Y.comp T.val, fun g z => by
      change Y (T.val (σ g z)) = π g (Y (T.val z))
      rw [T.property]
      exact congrArg (fun L : E →L[ℂ] E => L (T.val z)) (hY g).eq⟩
    have hU : e (U) = B r := by
      apply Subtype.ext
      change Y (J v r) = Y (r : E)
      rw [hJv]
    simp only [← hU, hJ, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hXYJ (x : H) (r : R) : (X * Y) (J x r) = J (A x) (B r) := by
    change X (Y (J x r)) = _
    rw [hYJ]
    exact hX (e.symm (B r)) x
  obtain ⟨x, hx⟩ : ∃ x, A x ≠ 0 := by
    by_contra! h
    exact hA0 (ContinuousLinearMap.ext h)
  let α := inner ℂ (A x) (A x)
  have hα : α ≠ 0 := fun h => hx (inner_self_eq_zero.mp h)
  have hsandwich : (((J (A x)).adjoint.comp (X * Y)).comp (J x)) = α • B := by
    ext1 r
    apply ext_inner_left ℂ
    intro s
    change inner ℂ s ((J (A x)).adjoint ((X * Y) (J x r))) = inner ℂ s (α • B r)
    rw [ContinuousLinearMap.adjoint_inner_right, hXYJ, hinner, inner_smul_right]
  have hBT : IsTraceClass B := by
    have h := isTraceClass_sandwich (X * Y) (J (A x)).adjoint (J x) hXY
    rw [hsandwich] at h
    simpa only [smul_smul, inv_mul_cancel₀ hα, one_smul] using isTraceClass_smul α⁻¹ _ h
  have hQY : R.starProjection * Y = (R.subtypeL.comp B).comp R.orthogonalProjectionOnto := by
    ext1 y
    change R.starProjection (Y y) = Y (R.starProjection y)
    exact congrArg (fun D : E →L[ℂ] E => D y) (hcomm Y hY).eq
  obtain ⟨hQYT, -, hQYtrace⟩ := operatorTraceCyclicity R E B R.subtypeL R.orthogonalProjectionOnto hBT
  have hproj : R.orthogonalProjectionOnto.comp R.subtypeL = ContinuousLinearMap.id ℂ R :=
    ContinuousLinearMap.ext fun r => R.orthogonalProjectionOnto_mem_subspace_eq_self r
  rw [hproj, ContinuousLinearMap.comp_id, ← hQY] at hQYtrace
  refine ⟨hQY ▸ hQYT, ?_⟩
  rw [hQYtrace]
  obtain ⟨ι, a, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ R
  let w (p : ι × κ) := J (a p.1) (b p.2)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro p q
    change inner ℂ (J (a p.1) (b p.2)) (J (a q.1) (b q.2)) = _
    rw [hinner, orthonormal_iff_ite.mp a.orthonormal, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [h1, h2, Prod.ext_iff]
  have hwspan : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal'] at hz
    have hzero (x : H) (r : R) : inner ℂ z (J x r) = 0 := by
      have hb (i : ι) (r : R) : inner ℂ z (J (a i) r) = 0 :=
        apply_eq_zero_of_basis b ((innerSL ℂ z).comp (J (a i))) (fun k =>
          hz _ (Submodule.subset_span ⟨(i, k), rfl⟩)) r
      exact apply_eq_zero_of_basis a ((innerSL ℂ z).comp (e.symm r).val) (fun i => hb i r) x
    have hker : (Submodule.span ℂ {u : E | ∃ (T : M) (x : H), u = T.val x}).topologicalClosure
        ≤ (innerSL ℂ z).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ z).isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨T, x, rfl⟩
      have h := hzero x (e T)
      rw [hJ, e.symm_apply_apply] at h
      exact h
    rw [hspan] at hker
    exact inner_self_eq_zero.mp (hker (Submodule.mem_top (x := z)))
  let d := HilbertBasis.mkOfOrthogonalEqBot hw hwspan
  have hd : (d : ι × κ → E) = w := HilbertBasis.coe_mkOfOrthogonalEqBot hw hwspan
  obtain ⟨hsum, htr⟩ := operatorTraceBasis E (X * Y) _ d hXY
  obtain ⟨hAsum, hAtr⟩ := operatorTraceBasis H A _ a hA
  obtain ⟨hBsum, hBtr⟩ := operatorTraceBasis R B _ b hBT
  rw [htr, hAtr, hBtr]
  simp only [traceIn, hd] at hsum ⊢
  rw [hsum.of_norm.tsum_prod]
  simp only [w, hXYJ, hinner]
  simp_rw [hBsum.of_norm.tsum_mul_left]
  exact hAsum.of_norm.tsum_mul_right _

end Langlands.Analysis.OperatorIdeals
