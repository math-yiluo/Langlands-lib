import Langlands.Shimura.Unitary.HarrisClozelNuclearSeries
import Langlands.Analysis.OperatorTraceProof

/-! # Trace class and trace on Hilbert tensor products -/

noncomputable section

open InnerProductSpace Langlands.Analysis.OperatorIdeals

namespace Langlands.Shimura.HarrisClozel

/-- A concrete realization of the Hilbert tensor product by a total family of pure tensors. -/
structure HilbertProduct (H M E : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : H →L[ℂ] M →L[ℂ] E
  pairing : ∀ x r y s, inner ℂ (J x r) (J y s) = inner ℂ x y * inner ℂ r s
  total : (Submodule.span ℂ {z : E | ∃ x r, z = J x r}).topologicalClosure = ⊤

namespace HilbertProduct

variable {H M E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (P : HilbertProduct H M E)

theorem norm_J (x : H) (r : M) : ‖P.J x r‖ = ‖x‖ * ‖r‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := congrArg norm (P.pairing x r x r)
  simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
    Real.norm_eq_abs, abs_norm, mul_pow] using h

theorem ext {C D : E →L[ℂ] E} (h : ∀ x r, C (P.J x r) = D (P.J x r)) : C = D := by
  have ht : (Submodule.span ℂ {z : E | ∃ x r, z = P.J x r}).topologicalClosure ≤ (C - D).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (C - D).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨x, r, rfl⟩
    exact sub_eq_zero.mpr (h x r)
  rw [P.total] at ht
  exact ContinuousLinearMap.ext fun z => sub_eq_zero.mp (ht (Submodule.mem_top (x := z)))

variable [CompleteSpace H] [CompleteSpace M] [CompleteSpace E]
  {A : H →L[ℂ] H} {B : M →L[ℂ] M} {C : E →L[ℂ] E}

/-- Products of nuclear expansions give a nuclear expansion on the tensor product. -/
theorem traceClass (hA : IsTraceClass A) (hB : IsTraceClass B)
    (hC : ∀ x r, C (P.J x r) = P.J (A x) (B r)) : IsTraceClass C := by
  obtain ⟨S⟩ := NuclearSeries.nonempty hA
  obtain ⟨T⟩ := NuclearSeries.nonempty hB
  let X (p : S.Index × T.Index) := P.J (S.x p.1) (T.x p.2)
  let Y (p : S.Index × T.Index) := P.J (S.y p.1) (T.y p.2)
  have hb : Summable (fun p => ‖X p‖ * ‖Y p‖) := by
    refine (S.bound.mul_of_nonneg T.bound (fun i => by change 0 ≤ _ * _; positivity)
      (fun j => by change 0 ≤ _ * _; positivity)).congr (fun p => ?_)
    simp only [X, Y, P.norm_J]
    ring
  let F := fun p => rankOne ℂ (X p) (Y p)
  have hs : Summable F := Summable.of_norm (by simpa only [F, norm_rankOne] using hb)
  have he : ∑' p, F p = C := by
    apply P.ext
    intro x r
    rw [hC]
    have hi (i : S.Index) : HasSum (fun j => F (i, j) (P.J x r))
        (P.J (inner ℂ (S.y i) x • S.x i) (B r)) := by
      have h := (T.expansion r).mapL (P.J (inner ℂ (S.y i) x • S.x i))
      simpa only [F, X, Y, rankOne_apply, P.pairing, Function.comp_apply,
        map_smul, smul_apply, mul_smul, smul_comm (inner ℂ (S.y i) x)] using h
    have hu := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E (P.J x r))).prod_fiberwise hi
    exact hu.unique ((S.expansion x).mapL (P.J.flip (B r)))
  have hF := hs.hasSum
  rw [he] at hF
  exact NuclearSeries.isTraceClass ⟨S.Index × T.Index, X, Y, hb, fun v =>
    hF.mapL (ContinuousLinearMap.apply ℂ E v)⟩

private theorem zero_on_basis {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis ι ℂ V) (D : V →L[ℂ] ℂ)
    (hd : ∀ i, D (b i) = 0) (x : V) : D x = 0 := by
  have h := (b.hasSum_repr x).mapL D
  simpa only [Function.comp_apply, map_smul, hd, smul_zero, tsum_zero, eq_comm] using h.tsum_eq

/-- The trace factors as a product of traces of the two operators. -/
theorem trace (hA : IsTraceClass A) (hB : IsTraceClass B)
    (hC : ∀ x r, C (P.J x r) = P.J (A x) (B r)) :
    operatorTrace C = operatorTrace A * operatorTrace B := by
  classical
  obtain ⟨ι, a, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ M
  let w (p : ι × κ) := P.J (a p.1) (b p.2)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro p q
    dsimp only [w]
    rw [P.pairing, orthonormal_iff_ite.mp a.orthonormal, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [Prod.ext_iff, h₁, h₂]
  have ht : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal'] at hz
    have hk : (Submodule.span ℂ {u : E | ∃ x r, u = P.J x r}).topologicalClosure ≤
        (innerSL ℂ z).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ z).isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨x, r, rfl⟩
      refine zero_on_basis a ((innerSL ℂ z).comp (P.J.flip r)) (fun i => ?_) x
      exact zero_on_basis b ((innerSL ℂ z).comp (P.J (a i))) (fun j =>
        hz _ (Submodule.subset_span ⟨(i, j), rfl⟩)) r
    rw [P.total] at hk
    exact inner_self_eq_zero.mp (hk (Submodule.mem_top (x := z)))
  let d := HilbertBasis.mkOfOrthogonalEqBot hw ht
  have hd : (d : ι × κ → E) = w := HilbertBasis.coe_mkOfOrthogonalEqBot hw ht
  obtain ⟨hs, hc⟩ := operatorTraceBasis E C _ d (P.traceClass hA hB hC)
  obtain ⟨hsa, ha⟩ := operatorTraceBasis H A _ a hA
  obtain ⟨hsb, hb⟩ := operatorTraceBasis M B _ b hB
  rw [hc, ha, hb]
  simp only [traceIn, hd] at hs ⊢
  rw [hs.of_norm.tsum_prod]
  simp only [w, hC, P.pairing]
  simp_rw [hsb.of_norm.tsum_mul_left]
  exact hsa.of_norm.tsum_mul_right _

end HilbertProduct
end Langlands.Shimura.HarrisClozel
