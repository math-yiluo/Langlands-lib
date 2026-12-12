import Langlands.Representation.RealReductive.TraceCasimirTensorStatement

/-! # Proof of invariance of the trace Casimir tensor -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

theorem traceCasimirTensor : TraceCasimirTensorStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R N Y s hY
  let a : Fin N → R.complexLieAlgebra := fun i => (1 : ℂ) ⊗ₜ[ℝ] Y i
  let b : Fin N → R.complexLieAlgebra := fun i => (s i : ℂ) • a i
  change (∑ i, a i ⊗ₜ[ℂ] b i) = (∑ i, b i ⊗ₜ[ℂ] a i) ∧
    (∀ X : R.complexLieAlgebra,
      (∑ i, (⁅X, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅X, b i⁆)) = 0) ∧
    (∀ k : R.maximalCompact,
      (∑ i, R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ] R.harishChandraPair.ad k (b i)) =
        ∑ i, a i ⊗ₜ[ℂ] b i)
  have hexpand (X : R.lieAlgebra) : (1 : ℂ) ⊗ₜ[ℝ] X =
      ∑ j, (R.lieTraceForm (Y j) X : ℂ) • a j := by
    conv_lhs => rw [← Y.sum_repr X]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [R.one_tmul_smul, repr_eq_lieTraceForm hY.orthonormal]
  refine ⟨?_, ?_, ?_⟩
  · simp only [b, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · have hreal (X : R.lieAlgebra) :
        (∑ i, (⁅(1 : ℂ) ⊗ₜ[ℝ] X, a i⁆ ⊗ₜ[ℂ] b i +
          a i ⊗ₜ[ℂ] ⁅(1 : ℂ) ⊗ₜ[ℝ] X, b i⁆)) = 0 := by
      let c (j i : Fin N) : ℂ := R.lieTraceForm (Y j) ⁅X, Y i⁆
      have hbracket (i : Fin N) :
          ⁅(1 : ℂ) ⊗ₜ[ℝ] X, a i⁆ = ∑ j, c j i • a j := by
        change ⁅(1 : ℂ) ⊗ₜ[ℝ] X, (1 : ℂ) ⊗ₜ[ℝ] Y i⁆ = _
        rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
        exact hexpand _
      have hbracket' (i : Fin N) :
          ⁅(1 : ℂ) ⊗ₜ[ℝ] X, b i⁆ = (s i : ℂ) • ∑ j, c j i • a j := by
        calc
          _ = (s i : ℂ) • ⁅(1 : ℂ) ⊗ₜ[ℝ] X, a i⁆ :=
            lie_smul (R := ℂ) (s i : ℂ) ((1 : ℂ) ⊗ₜ[ℝ] X) (a i)
          _ = _ := congrArg ((s i : ℂ) • ·) (hbracket i)
      have hskew (i j : Fin N) : (s i : ℂ) * c j i + (s j : ℂ) * c i j = 0 := by
        have h := sign_mul_lieTraceForm_antisymm
          (fun i => (R.dagger_eq_smul_of_adapted hY.adapted i).1)
          (fun i => (R.dagger_eq_smul_of_adapted hY.adapted i).2) X i j
        dsimp only [c]
        exact_mod_cast h
      let p (i j : Fin N) : R.complexLieAlgebra ⊗[ℂ] R.complexLieAlgebra :=
        ((s i : ℂ) * c j i) • (a j ⊗ₜ[ℂ] a i)
      let q (i j : Fin N) : R.complexLieAlgebra ⊗[ℂ] R.complexLieAlgebra :=
        ((s i : ℂ) * c j i) • (a i ⊗ₜ[ℂ] a j)
      calc
        _ = (∑ i, ∑ j, p i j) + (∑ i, ∑ j, q i j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hbracket' i]
          simp only [b, hbracket, TensorProduct.tmul_smul, TensorProduct.sum_tmul,
            TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul, p, q]
        _ = (∑ i, ∑ j, (p i j + q j i)) := by
          rw [Finset.sum_comm (f := q)]
          simp only [Finset.sum_add_distrib]
        _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [p, q, ← add_smul, hskew, zero_smul]
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      calc
        _ = z • (∑ i, (⁅(1 : ℂ) ⊗ₜ[ℝ] X, a i⁆ ⊗ₜ[ℂ] b i +
            a i ⊗ₜ[ℂ] ⁅(1 : ℂ) ⊗ₜ[ℝ] X, b i⁆)) := by
          rw [hz, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_lie (R := ℂ) z ((1 : ℂ) ⊗ₜ[ℝ] X) (a i),
            smul_lie (R := ℂ) z ((1 : ℂ) ⊗ₜ[ℝ] X) (b i), smul_add]
          exact congrArg₂ (· + ·)
            (TensorProduct.smul_tmul' z ⁅(1 : ℂ) ⊗ₜ[ℝ] X, a i⁆ (b i)).symm
            (TensorProduct.tmul_smul z (a i) ⁅(1 : ℂ) ⊗ₜ[ℝ] X, b i⁆)
        _ = 0 := by rw [hreal, smul_zero]
    | add X X' hX hX' =>
      calc
        _ = (∑ i, (⁅X, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅X, b i⁆)) +
            (∑ i, (⁅X', a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅X', b i⁆)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add]
          abel
        _ = 0 := by rw [hX, hX', add_zero]
  · intro k
    let o (j i : Fin N) : ℂ := R.lieTraceForm (Y j) (R.maximalCompactAdjoint k (Y i))
    have hAd (i : Fin N) : R.harishChandraPair.ad k (a i) = ∑ j, o j i • a j := by
      change R.harishChandraPair.ad k ((1 : ℂ) ⊗ₜ[ℝ] Y i) = _
      rw [harishChandraPair_ad, pairAdjoint_tmul]
      exact hexpand _
    have hweight (j l : Fin N) :
        (∑ i, (s i : ℂ) * (o j i * o l i)) = if j = l then (s j : ℂ) else 0 := by
      have ho : (∑ i, o j i * o l i) = if j = l then 1 else 0 := by
        have h := congrArg Complex.ofReal
          (sum_lieTraceForm_maximalCompactAdjoint hY.orthonormal k j l)
        simpa only [o, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite, Complex.ofReal_zero,
          Complex.ofReal_one] using h
      calc
        _ = ∑ i, (s j : ℂ) * (o j i * o l i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : s i = s j
          · rw [h]
          · have hz : o j i = 0 := by simp [o, hY.lieTraceForm_adjoint_eq_zero k h]
            simp [hz]
        _ = _ := by rw [← Finset.mul_sum, ho]; split_ifs <;> simp
    have hterm (i : Fin N) :
        R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ] R.harishChandraPair.ad k (b i) =
        ∑ j, ∑ l, ((s i : ℂ) * (o j i * o l i)) • (a j ⊗ₜ[ℂ] a l) := by
      calc
        _ = (s i : ℂ) • ((∑ j, o j i • a j) ⊗ₜ[ℂ] (∑ l, o l i • a l)) := by
          simp only [b, map_smul, hAd, TensorProduct.tmul_smul]
        _ = _ := by
          simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum,
            TensorProduct.smul_tmul_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp only [b, TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hweight]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro l _ hl
      rw [ite_eq_right hl.symm, zero_smul]
    · exact fun hj => False.elim (hj (Finset.mem_univ j))

end Langlands.RealReductive
