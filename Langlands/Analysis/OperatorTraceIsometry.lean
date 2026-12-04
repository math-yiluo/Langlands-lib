import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.HilbertSchmidtProductTraceClassProof
import Langlands.Analysis.TraceClassFactorizationProof
import Langlands.Analysis.HilbertSchmidtBasisProof

/-! # Conjugation of trace-class operators by a linear isometric equivalence

For a linear isometric equivalence `e : H ≃ₗᵢ[ℂ] J` of complex Hilbert spaces and a bounded
operator `T` on `H`, the conjugate `e ∘ T ∘ e⁻¹` (`isometryConj e T`) is Hilbert–Schmidt or trace
class when `T` is, and has the same trace (`operatorTrace_isometryConj`).
-/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  (e : H ≃ₗᵢ[ℂ] J)

/-- The conjugate `e ∘ T ∘ e⁻¹` of an operator `T` on `H` by `e : H ≃ₗᵢ[ℂ] J`. -/
def isometryConj (T : H →L[ℂ] H) : J →L[ℂ] J :=
  (e.toContinuousLinearEquiv : H →L[ℂ] J).comp (T.comp (e.symm.toContinuousLinearEquiv : J →L[ℂ] H))

@[simp]
theorem isometryConj_apply (T : H →L[ℂ] H) (x : H) : isometryConj e T (e x) = e (T x) := by
  simp [isometryConj]

theorem isometryConj_comp (T U : H →L[ℂ] H) :
    isometryConj e (T.comp U) = (isometryConj e T).comp (isometryConj e U) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp

/-- Conjugating by the inverse isometry recovers the original operator. -/
theorem isometryConj_symm (T : H →L[ℂ] H) :
    isometryConj e.symm (isometryConj e T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [LinearIsometryEquiv.symm_apply_apply, isometryConj_apply] using
    isometryConj_apply e.symm (isometryConj e T) (e x)

variable [CompleteSpace J]

omit [CompleteSpace J] in
private theorem orthogonal_isometry_basis_eq_bot {ι : Type*} (b : HilbertBasis ι ℂ H) :
    (Submodule.span ℂ (Set.range fun i => e (b i)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy (i : ι) : ⟪b i, y⟫_ℂ = 0 := by
    have hb : e (b i) ∈ Submodule.span ℂ (Set.range fun j => e (b j)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h := Submodule.inner_right_of_mem_orthogonal hb hx
    rwa [LinearIsometryEquiv.inner_map_map] at h
  have hzero : y = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    rw [b.repr_apply_apply]
    exact hy i
  rw [hzero, map_zero, Submodule.mem_bot]

/-- The Hilbert basis obtained by applying `e` to the vectors of a Hilbert basis. -/
def isometryHilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) : HilbertBasis ι ℂ J :=
  HilbertBasis.mkOfOrthogonalEqBot (b.orthonormal.comp_linearIsometryEquiv e)
    (orthogonal_isometry_basis_eq_bot e b)

@[simp]
theorem isometryHilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    isometryHilbertBasis e b i = e (b i) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Conjugation preserves the Hilbert–Schmidt condition. -/
theorem isHilbertSchmidt_isometryConj (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (isometryConj e T) := by
  obtain ⟨s, b, hb⟩ := hT
  let c := isometryHilbertBasis e b
  have hc : Summable (fun i => ‖isometryConj e T (c i)‖ ^ 2) := by
    simpa only [c, isometryHilbertBasis_apply, isometryConj_apply,
      LinearIsometryEquiv.norm_map] using hb
  obtain ⟨t, d, _⟩ := exists_hilbertBasis ℂ J
  exact ⟨t, d, (hilbertSchmidtBasisIndependence J J s t _ c d).1.mp hc⟩

variable [CompleteSpace H]

/-- Conjugation preserves the trace-class condition. -/
theorem isTraceClass_isometryConj (T : H →L[ℂ] H) (hT : IsTraceClass T) :
    IsTraceClass (isometryConj e T) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := traceClassFactorization H T hT
  rw [hUV, isometryConj_comp]
  exact hilbertSchmidtProductTraceClass J J _ _
    (isHilbertSchmidt_isometryConj e V hV) (isHilbertSchmidt_isometryConj e U hU)

/-- Conjugation by a linear isometric equivalence preserves the trace. -/
theorem operatorTrace_isometryConj (T : H →L[ℂ] H) (hT : IsTraceClass T) :
    operatorTrace (isometryConj e T) = operatorTrace T := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ H
  let c := isometryHilbertBasis e b
  rw [(operatorTraceBasis J _ s c (isTraceClass_isometryConj e T hT)).2,
    (operatorTraceBasis H T s b hT).2, traceIn, traceIn]
  exact tsum_congr fun i => by
    simp only [c, isometryHilbertBasis_apply, isometryConj_apply,
      LinearIsometryEquiv.inner_map_map]

end Langlands.Analysis.OperatorIdeals
