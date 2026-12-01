import Langlands.Algebra.SplitOrderStableLattice
import Langlands.Algebra.RegularTrace
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # Integral orders in a split matrix chart -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.CentralSimple

open Module Langlands.Algebra

private theorem regularTrace_algEquiv {K B C : Type*} [Field K] [Ring B] [Ring C]
    [Algebra K B] [Algebra K C] (e : B ≃ₐ[K] C) (x : B) :
    regularTrace K C (e x) = regularTrace K B x := by
  have h : LinearMap.mulLeft K (e x) = e.toLinearEquiv.conj (LinearMap.mulLeft K x) := by
    ext y
    simp [LinearEquiv.conj_apply]
  rw [regularTrace_apply, h, LinearMap.trace_conj', regularTrace_apply]

variable {F A K : Type*} [Field F] [Field K] [Ring A] [Algebra F A] [Algebra F K]
  [FiniteDimensional F A]

private theorem regularTrace_tmul_one (x : A) :
    regularTrace K (K ⊗[F] A) ((1 : K) ⊗ₜ[F] x) = algebraMap F K (regularTrace F A x) := by
  have h : LinearMap.mulLeft K ((1 : K) ⊗ₜ[F] x) = (LinearMap.mulLeft F x).baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      LinearMap.baseChange_tmul, LinearMap.mulLeft_apply]
  rw [regularTrace_apply, h, LinearMap.trace_baseChange, regularTrace_apply]

variable {I : Type*} [Fintype I] {n : ℕ} (b : Basis I F A)

private theorem integral_coord_sum (O : Subring K) (c : Basis I K (Matrix (Fin n) (Fin n) K))
    (hc : ∀ i j k, c i j k ∈ O) {x : Matrix (Fin n) (Fin n) K}
    (h : ∀ i, c.repr x i ∈ O) : x ∈ O.matrix := by
  change ∀ j k, x j k ∈ O
  intro j k
  rw [← c.sum_repr x]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact O.sum_mem fun i _ => O.mul_mem (h i) (hc i j k)

private theorem regularTrace_mem_matrix (O : Subring K) {x : Matrix (Fin n) (Fin n) K}
    (hx : x ∈ O.matrix) : regularTrace K _ x ∈ O := by
  let u := Matrix.stdBasis K (Fin n) (Fin n)
  have hrepr : ∀ (y : Matrix (Fin n) (Fin n) K) q, u.repr y q = y q.1 q.2 := by
    intro y q
    have hsum : (∑ p : Fin n × Fin n, y p.1 p.2 • u p) = y := by
      calc
        (∑ p : Fin n × Fin n, y p.1 p.2 • u p) =
            ∑ i, ∑ j, y i j • u (i, j) :=
          Fintype.sum_prod_type' (fun i j => y i j • u (i, j))
        _ = y := by
          simp only [u, Matrix.stdBasis_eq_single, Matrix.smul_single, smul_eq_mul, mul_one]
          exact (Matrix.matrix_eq_sum_single y).symm
    calc
      u.repr y q = u.repr (∑ p : Fin n × Fin n, y p.1 p.2 • u p) q :=
        congrArg (fun z => u.repr z q) hsum.symm
      _ = y q.1 q.2 := by rw [Basis.repr_sum_self]
  rw [regularTrace_apply, LinearMap.trace_eq_matrix_trace K u, Matrix.trace]
  refine O.sum_mem fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, LinearMap.mulLeft_apply]
  have hi : u i ∈ O.matrix := by
    obtain ⟨j, k⟩ := i
    change ∀ l m, u (j, k) l m ∈ O
    intro l m
    simp only [u, Matrix.stdBasis_eq_single, Matrix.single_apply]
    split
    · exact O.one_mem
    · exact O.zero_mem
  exact (O.matrix.mul_mem hx hi : x * u i ∈ O.matrix) i.1 i.2

variable [CharZero F] [IsSimpleRing A] [DecidableEq I]

/-- The regular-trace dual basis to a scalar basis of a simple algebra in characteristic zero. -/
def regularTraceDualBasis : Basis I F A :=
  LinearMap.BilinForm.dualBasis (regularTraceForm F A) (regularTraceForm_nondegenerate F A) b

private theorem repr_eq_regularTrace (x : A) (i : I) :
    b.repr x i = regularTrace F A (x * regularTraceDualBasis b i) := by
  have h := LinearMap.BilinForm.dualBasis_repr_apply (regularTraceForm_nondegenerate F A)
    (regularTraceDualBasis b) x i
  rw [regularTraceDualBasis, LinearMap.BilinForm.dualBasis_dualBasis _
    (regularTraceForm_isSymm F A) b] at h
  exact h

private theorem repr_baseChange_eq_regularTrace (x : K ⊗[F] A) (i : I) :
    (b.baseChange K).repr x i = regularTrace K (K ⊗[F] A) (x * (1 ⊗ₜ[F] regularTraceDualBasis b i)) := by
  let f := (Finsupp.lapply i).comp (b.baseChange K).repr.toLinearMap
  let g := (regularTrace K (K ⊗[F] A)).comp
    (LinearMap.mulRight K ((1 : K) ⊗ₜ[F] regularTraceDualBasis b i))
  suffices f = g from LinearMap.congr_fun this x
  apply (b.baseChange K).ext
  intro j
  change (b.baseChange K).repr (b.baseChange K j) i =
    regularTrace K (K ⊗[F] A) (b.baseChange K j * (1 ⊗ₜ[F] regularTraceDualBasis b i))
  rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, regularTrace_tmul_one, repr_eq_regularTrace b (b j) i, Algebra.smul_def, mul_one]

variable (O : Subring K) [IsPrincipalIdealRing O] [IsFractionRing O K]
  (e : K ⊗[F] A ≃ₐ[K] Matrix (Fin n) (Fin n) K)

/-- Adjust a split chart to a basis of the generated column lattice. -/
def integralSplitChart : K ⊗[F] A ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
  e.trans (splitOrderLatticeChart O ((b.baseChange K).map e.toLinearEquiv))

/-- Integral multiplication and dual-basis coordinates identify the order with the matrix order. -/
theorem integralSplitChart_mem_iff
    (hmul : ∀ i j k, algebraMap F K (b.repr (b i * b j) k) ∈ O)
    (hdual : ∀ i k, algebraMap F K (b.repr (regularTraceDualBasis b i) k) ∈ O)
    (x : K ⊗[F] A) :
    integralSplitChart b O e x ∈ O.matrix ↔ ∀ i, (b.baseChange K).repr x i ∈ O := by
  let s := integralSplitChart b O e
  let c := (b.baseChange K).map s.toLinearEquiv
  have hmul' : ∀ i j k, ((b.baseChange K).map e.toLinearEquiv).repr
      (((b.baseChange K).map e.toLinearEquiv) i * ((b.baseChange K).map e.toLinearEquiv) j) k ∈ O := by
    intro i j k
    simpa [Basis.baseChange_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.smul_def] using hmul i j k
  have hc : ∀ i j k, c i j k ∈ O := fun i j k =>
    splitOrderLatticeChart_basis_entry_mem O ((b.baseChange K).map e.toLinearEquiv) hmul' i j k
  have hrepr (y : K ⊗[F] A) (i : I) : c.repr (s y) i = (b.baseChange K).repr y i := by
    simp [c]
  change s x ∈ O.matrix ↔ _
  constructor
  · intro hx i
    rw [repr_baseChange_eq_regularTrace, ← regularTrace_algEquiv s, map_mul]
    have hd : s ((1 : K) ⊗ₜ[F] regularTraceDualBasis b i) ∈ O.matrix := by
      apply integral_coord_sum O c hc
      intro k
      rw [hrepr, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
      exact hdual i k
    exact regularTrace_mem_matrix O (O.matrix.mul_mem hx hd)
  · intro hx
    apply integral_coord_sum O c hc
    simpa only [hrepr] using hx

end Langlands.CentralSimple
