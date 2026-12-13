import Langlands.Representation.RealReductive.TracePowerContraction
import Langlands.Representation.RealReductive.TracePowerCentralElements

/-! # Adjoint contraction in adapted coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {d : ℕ} {Y : Module.Basis (Fin d) ℝ R.lieAlgebra} {s : Fin d → ℝ}

/-- The element representing the covector with coordinates `a` for the
invariant trace pairing, using the signs of an adapted basis. -/
def signedTraceVector (Y : Module.Basis (Fin d) ℝ R.lieAlgebra) (s a : Fin d → ℝ) :
    R.lieAlgebra := ∑ j, (s j * a j) • Y j

private theorem invariant_adjoint_swap (g : G) (X Z : R.lieAlgebra) :
    involutionInvariantForm R.dagger (X : A) (R.adjoint g Z) =
      involutionInvariantForm R.dagger (Z : A) (R.adjoint g⁻¹ X) := by
  simp only [involutionInvariantForm, coe_adjoint_apply, map_inv R.toUnits, inv_inv,
    R.dagger.apply_mul, mul_assoc]
  congr 1
  · rw [← mul_assoc, regularTrace_mul_swap, mul_assoc]
  · rw [← mul_assoc, regularTrace_mul_swap, mul_assoc]

private theorem signed_coordinate (hY : InfinitesimalBound.IsAdapted Y s)
    (g : G) (i j : Fin d) :
    s j * R.lieTraceForm (Y i) (R.adjoint g (Y j)) =
      s i * R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)) := by
  obtain ⟨hi, hi'⟩ := R.dagger_eq_smul_of_adapted hY.adapted i
  obtain ⟨hj, hj'⟩ := R.dagger_eq_smul_of_adapted hY.adapted j
  rw [lieTraceForm, lieTraceForm, involutionTraceForm_eq_mul_invariantForm R.dagger hi' hi,
    involutionTraceForm_eq_mul_invariantForm R.dagger hj' hj, invariant_adjoint_swap]
  ring

/-- Evaluate orbit energy by applying the covector to the inversely translated basis. -/
theorem adjointTraceEnergy_signedTraceVector (hY : InfinitesimalBound.IsAdapted Y s)
    (a : Fin d → ℝ) (g : G) :
    R.adjointTraceEnergy (signedTraceVector Y s a) g =
    ∑ i, (∑ j, R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)) * a j) ^ 2 := by
  rw [adjointTraceEnergy, ← sum_lieTraceForm_mul hY.orthonormal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.lieTraceForm_comm, ← sq]
  have he : R.lieTraceForm (Y i) (R.adjoint g (signedTraceVector Y s a)) =
      s i * ∑ j, R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)) * a j := by
    simp only [signedTraceVector, map_sum, map_smul]
    conv_lhs => rw [lieTraceForm, coe_sum_smul, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    change s j * a j * R.lieTraceForm (Y i) (R.adjoint g (Y j)) = _
    rw [mul_right_comm, signed_coordinate hY, mul_assoc]
  rw [he, mul_pow, sq (s i), (R.dagger_eq_smul_of_adapted hY.adapted i).2, one_mul]

/-- A unit covector with vanishing positive regular traces contracts strictly
under a change of basis by an adjoint action. -/
theorem exists_adjoint_sum_sq_lt_one (hY : InfinitesimalBound.IsAdapted Y s)
    (a : Fin d → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (ht : ∀ m : ℕ, regularTrace A ((signedTraceVector Y s a : A) ^ (m+1)) = 0) :
    ∃ g : G, (∑ i, (∑ j, R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)) * a j) ^ 2) < 1 := by
  have h1 : R.adjointTraceEnergy (signedTraceVector Y s a) 1 = 1 := by
    have ho (X : R.lieAlgebra) : R.adjoint 1 X = X := by apply Subtype.ext; simp
    rw [adjointTraceEnergy_signedTraceVector hY]
    simpa only [inv_one, ho, hY.orthonormal, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using ha
  have hn : signedTraceVector Y s a ≠ 0 := by
    intro hz
    rw [hz, adjointTraceEnergy_one, lieTraceForm, ZeroMemClass.coe_zero, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨g, hg⟩ := R.exists_adjoint_trace_lt_of_regularTrace_pow_eq_zero _ hn ht
  rw [h1, adjointTraceEnergy_signedTraceVector hY] at hg
  exact ⟨g, hg⟩

/-- Coefficients of the regular matrix of the vector associated to a covector. -/
theorem regularMatrix_signedTraceVector (a : Fin d → ℝ) (p q : Fin (Module.finrank ℝ A)) :
    regularMatrix (signedTraceVector Y s a : A) p q =
      ∑ i, (s i * regularMatrix (Y i : A) p q) * a i := by
  unfold signedTraceVector regularMatrix
  rw [coe_sum_smul, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_right_comm]

end Langlands.RealReductive.RealReductiveGroup
