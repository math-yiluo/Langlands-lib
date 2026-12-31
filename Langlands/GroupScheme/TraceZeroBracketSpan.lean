import Langlands.Algebra.CentralSimpleTraceFunctional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Central.End
import Mathlib.Algebra.Lie.Basic
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.LinearAlgebra.Trace

/-! # Bracket spans of trace-zero factors over a finite extension -/

noncomputable section
open Module
open scoped TensorProduct
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
open CentralSimple
variable {K E A : Type u} [Field K] [CharZero K] [Field E] [CharZero E]
  [Algebra K E] [FiniteDimensional K E] [LieRing A] [LieAlgebra K A]

/-- A map out of the kernel of a cyclic functional nonzero on the identity
and preserving commutators has image spanned by brackets over the base field. -/
theorem mem_bracket_span_of_cyclic {B : Type u} [Ring B] [Algebra E B] [FiniteDimensional E B]
    [Algebra.IsCentral E B] [IsSimpleRing B] [Algebra K B] [IsScalarTower K E B]
    (T : B →ₗ[E] E) (h1 : T 1 ≠ 0) (ht : ∀ x y : B, T (x * y) = T (y * x))
    (i : LinearMap.ker T →ₗ[K] A)
    (hb : ∀ x y z : LinearMap.ker T, z.val = x.val * y.val - y.val * x.val → i z = ⁅i x, i y⁆)
    (x : LinearMap.ker T) : i x ∈ Submodule.span K {⁅i u, i w⁆ |
      (u : LinearMap.ker T) (w : LinearMap.ker T)} := by
  let P : B →ₗ[E] LinearMap.ker T :=
    { toFun := fun b => ⟨b - (T b / T 1) • (1 : B), by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]⟩
      map_add' := fun b c => Subtype.ext (by
        change b + c - (T (b + c) / T 1) • (1 : B) =
          (b - (T b / T 1) • 1) + (c - (T c / T 1) • 1)
        rw [map_add, add_div, add_smul]
        abel)
      map_smul' := fun a b => Subtype.ext (by
        change a • b - (T (a • b) / T 1) • (1 : B) = a • (b - (T b / T 1) • 1)
        rw [map_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]) }
  have hP (b : B) : (P b).val = b - (T b / T 1) • (1 : B) := rfl
  have hcomm (b c : B) : (P (b * c - c * b)).val =
      (P b).val * (P c).val - (P c).val * (P b).val := by
    rw [hP, map_sub, ht b c, sub_self, zero_div, zero_smul, sub_zero]
    simp only [hP, sub_mul, mul_sub, smul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [smul_comm (T b / T 1) (T c / T 1)]
    abel
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let g : B →ₗ[K] K := φ ∘ₗ i ∘ₗ P.restrictScalars K
  have hg (b c : B) : g (b * c) = g (c * b) := by
    rw [← sub_eq_zero, ← map_sub]
    change φ (i (P (b * c - c * b))) = 0
    rw [hb _ _ _ (hcomm b c)]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span ⟨P b, P c, rfl⟩)
  have hc : g ∘ₗ (Algebra.linearMap E B).restrictScalars K = 0 := by
    ext a
    have ha : P (algebraMap E B a) = 0 := by
      apply Subtype.ext
      rw [hP, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ h1,
        sub_self, Submodule.coe_zero]
    change φ (i (P (algebraMap E B a))) = 0
    rw [ha, map_zero, map_zero]
  have hx : P x.val = x := Subtype.ext (by
    rw [hP, LinearMap.mem_ker.mp x.property, zero_div, zero_smul, sub_zero])
  calc
    φ (i x) = g x.val := congrArg (fun y => φ (i y)) hx.symm
    _ = 0 := by
      rw [eq_trace_mul_reducedTrace K E B _ hg, traceFunctionalConstant, hc, map_zero,
        mul_zero, zero_mul, map_zero]

/-- The bracket-span hypothesis for a special linear factor. -/
theorem mem_bracket_span_trace {V : Type u} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module K V] [IsScalarTower K E V] (hd : 0 < finrank E V)
    (i : LinearMap.ker (LinearMap.trace E V) →ₗ[K] A)
    (hb : ∀ x y z : LinearMap.ker (LinearMap.trace E V),
      z.val = x.val * y.val - y.val * x.val → i z = ⁅i x, i y⁆)
    (x : LinearMap.ker (LinearMap.trace E V)) :
    i x ∈ Submodule.span K {⁅i u, i w⁆ |
      (u : LinearMap.ker (LinearMap.trace E V)) (w : LinearMap.ker (LinearMap.trace E V))} := by
  let : NeZero (finrank E V) := ⟨hd.ne'⟩
  let e := LinearMap.toMatrixAlgEquiv (finBasis E V)
  let : IsSimpleRing (End E V) := ⟨e.toRingEquiv.mapTwoSidedIdeal.isSimpleOrder⟩
  refine mem_bracket_span_of_cyclic _ ?_ (LinearMap.trace_mul_comm E) i hb x
  rw [LinearMap.trace_one]
  exact Nat.cast_ne_zero.mpr hd.ne'

/-- The bracket-span hypothesis for a norm-one division factor. -/
theorem mem_bracket_span_reducedTrace {D : Type u} [DivisionRing D] [Algebra E D]
    [FiniteDimensional E D] [Algebra.IsCentral E D] [Algebra K D] [IsScalarTower K E D]
    (i : LinearMap.ker (reducedTraceLinear E D) →ₗ[K] A)
    (hb : ∀ x y z : LinearMap.ker (reducedTraceLinear E D),
      z.val = x.val * y.val - y.val * x.val → i z = ⁅i x, i y⁆)
    (x : LinearMap.ker (reducedTraceLinear E D)) :
    i x ∈ Submodule.span K {⁅i u, i w⁆ |
      (u : LinearMap.ker (reducedTraceLinear E D)) (w : LinearMap.ker (reducedTraceLinear E D))} := by
  let e := finiteGaloisSplittingChart E D
  let L := finiteGaloisSplittingField E D
  refine mem_bracket_span_of_cyclic _ ?_ ?_ i hb x
  · have h : reducedTraceLinear E D 1 = (reducedDegree E D : E) := by
      apply (algebraMap E L).injective
      rw [algebraMap_reducedTraceLinear E D e, ← Algebra.TensorProduct.one_def,
        map_one, Matrix.trace_one, Fintype.card_fin, map_natCast]
    rw [h]
    exact Nat.cast_ne_zero.mpr (reducedDegree_pos E D).ne'
  · intro b c
    apply (algebraMap E L).injective
    rw [algebraMap_reducedTraceLinear E D e, algebraMap_reducedTraceLinear E D e,
      ← one_mul (1 : L), ← Algebra.TensorProduct.tmul_mul_tmul,
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul, Matrix.trace_mul_comm]

end Langlands.GroupScheme.KottwitzHilbert
