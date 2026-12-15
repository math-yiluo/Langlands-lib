import Langlands.Analysis.TraceClassFiniteRankSeries

/-! # Rank-one expansions for trace-class operators on complex Hilbert spaces -/

noncomputable section

open InnerProductSpace Langlands.Analysis.OperatorIdeals

namespace Langlands.Shimura.HarrisClozel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A rank-one expansion with summable operator norms, specified on vectors. -/
structure NuclearSeries (A : E →L[ℂ] E) where
  Index : Type
  x : Index → E
  y : Index → E
  bound : Summable (fun i => ‖x i‖ * ‖y i‖)
  expansion : ∀ v, HasSum (fun i => inner ℂ (y i) v • x i) (A v)

namespace NuclearSeries

variable {A : E →L[ℂ] E}

/-- Expand the positive square root of the left modulus on a Hilbert basis. -/
theorem nonempty (hA : IsTraceClass A) : Nonempty (NuclearSeries A) := by
  obtain ⟨s, b, hb⟩ := hA
  obtain ⟨U, hU, he⟩ := leftModulusFactorization E A
  let B := CFC.sqrt (leftModulus A)
  have hB : B * B = leftModulus A :=
    CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg (A * star A))
  have ha : B.adjoint = B := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg (leftModulus A))).isSelfAdjoint
  refine ⟨⟨s, fun i => B (b i), fun i => U.adjoint (B (b i)), ?_, fun v => ?_⟩⟩
  · refine hb.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i => ?_)
    have h : ‖U.adjoint (B (b i))‖ ≤ ‖B (b i)‖ := by
      refine (U.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      rwa [LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
    rw [← sq, ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, ha]
    change (inner ℂ (b i) ((B * B) (b i))).re = _
    rw [hB]
  · have h := (b.hasSum_repr (B (U v))).mapL B
    have hv : B (B (U v)) = A v := by
      change (B * B) (U v) = _
      rw [hB]
      exact DFunLike.congr_fun he.symm v
    simpa only [map_smul, HilbertBasis.repr_apply_apply, hv, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right B, ha] using h

/-- Pointwise expansion and summability of norms give convergence in operator norm. -/
theorem hasSum (S : NuclearSeries A) : HasSum (fun i => rankOne ℂ (S.x i) (S.y i)) A := by
  let T := fun i => rankOne ℂ (S.x i) (S.y i)
  have hs : Summable T := Summable.of_norm (by simpa only [T, norm_rankOne] using S.bound)
  have he : ∑' i, T i = A := by
    ext1 v
    exact (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E v)).unique (S.expansion v)
  have hT := hs.hasSum
  rw [he] at hT
  exact hT

/-- The summable rank-one expansion implies the basis definition of trace class. -/
theorem isTraceClass (S : NuclearSeries A) : IsTraceClass A := by
  classical
  let T := fun i => rankOne ℂ (S.x i) (S.y i)
  have hr (i : S.Index) : (T i).toLinearMap.range ≤ Submodule.span ℂ {S.x i} := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.smul_mem _ (inner ℂ (S.y i) v) (Submodule.subset_span (Set.mem_singleton _))
  refine traceClassFiniteRankSeries E S.Index T A (fun i => Submodule.finiteDimensional_of_le
    (hr i)) ?_ S.hasSum
  refine S.bound.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
  have hf : Module.finrank ℂ (T i).toLinearMap.range ≤ 1 := by
    refine (Submodule.finrank_mono (hr i)).trans ?_
    simpa using (finrank_span_le_card (R := ℂ) ({S.x i} : Set E))
  change _ ≤ ‖S.x i‖ * ‖S.y i‖
  rw [← norm_rankOne (𝕜 := ℂ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hf)

end NuclearSeries
end Langlands.Shimura.HarrisClozel
