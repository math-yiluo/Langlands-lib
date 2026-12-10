import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.ParabolicLanglands

/-!
# The trace complement of the split component
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem regularTrace_dagger (Z : 𝔸) : regularTrace 𝔸 (R.dagger Z) = regularTrace 𝔸 Z := by
  obtain ⟨b, hb⟩ := exists_involutionTraceForm_orthonormal R.dagger_isPositive
  simp only [regularTrace_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  change Matrix.trace (Algebra.leftMulMatrix b (R.dagger Z)) =
    Matrix.trace (Algebra.leftMulMatrix b Z)
  rw [leftMulMatrix_involution hb, Matrix.trace_transpose]

/-- On a split vector, the positive trace form is twice the ordinary trace form. -/
theorem involutionTraceForm_of_split (X : 𝔸) {H : 𝔸} (hH : H ∈ P.splitPart) :
    involutionTraceForm R.dagger H X = 2 * traceForm X H := by
  rw [involutionTraceForm_apply]
  have htrace : regularTrace 𝔸 (R.dagger X * H) = traceForm X H := by
    calc
      regularTrace 𝔸 (R.dagger X * H) = regularTrace 𝔸 (R.dagger (H * X)) := by
        rw [R.dagger.apply_mul, P.dagger_eq _ hH]
      _ = regularTrace 𝔸 (H * X) := regularTrace_dagger _
      _ = traceForm X H := traceForm_comm H X
  rw [htrace, P.dagger_eq _ hH, regularTrace_apply]
  change traceForm H X + traceForm X H = _
  rw [traceForm_comm H]
  ring

/-- Subtracting the split projection from a Levi vector gives a vector in
the trace-orthogonal zero Levi subalgebra. -/
theorem sub_splitProj_mem_zeroLeviLieAlgebra {X : 𝔸} (hX : X ∈ P.leviLie) :
    ∃ h : X - P.splitProj X ∈ R.lieAlgebra,
      (⟨X - P.splitProj X, h⟩ : R.lieAlgebra) ∈ P.zeroLeviLieAlgebra := by
  have hd := P.leviLie.sub_mem hX (P.splitPart_le_leviLie (P.splitProj_mem X))
  obtain ⟨h, hc⟩ := P.mem_leviLie.mp hd
  refine ⟨h, (P.mem_zeroLeviLieAlgebra _).mpr fun H hH => ⟨(hc H hH).eq, ?_⟩⟩
  have hz := P.involutionTraceForm_sub_splitProj X hH
  rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ hH] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

end Langlands.RealReductive.ParabolicPair
