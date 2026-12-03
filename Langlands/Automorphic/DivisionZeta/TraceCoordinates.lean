import Langlands.Automorphic.DivisionGlobalZetaFunctionalEquationStatement
import Langlands.Global.RankinSelberg.EqualAnalyticPoissonGL
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Reduced-trace coordinates on the adelic algebra -/

noncomputable section

open MeasureTheory
open scoped Classical Matrix TensorProduct

namespace Langlands.Automorphic.DivisionZeta

open CentralSimple Global GroupScheme
open Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "R" => Adeles F
local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A

omit [Algebra.IsCentral F A] in
@[simp] theorem rowCoordinates_apply (x : B) (i : Fin 1) (j : Fin d) :
    rowCoordinates F A x i j = ((b).baseChange R).repr x j := rfl

omit [Algebra.IsCentral F A] in
@[simp] theorem rowCoordinates_zero : rowCoordinates F A (0 : B) = 0 := by
  ext
  simp

omit [NumberField F] in
private theorem reducedTrace_one : reducedTraceLinear F A 1 = (reducedDegree F A : F) := by
  let e := finiteGaloisSplittingChart F A
  apply (algebraMap F (finiteGaloisSplittingField F A)).injective
  rw [algebraMap_reducedTraceLinear F A e]
  change (e 1).trace = _
  simp

omit [NumberField F] in
private theorem reducedTrace_mul_comm (x y : A) :
    reducedTraceLinear F A (x * y) = reducedTraceLinear F A (y * x) := by
  let e := finiteGaloisSplittingChart F A
  apply (algebraMap F (finiteGaloisSplittingField F A)).injective
  rw [algebraMap_reducedTraceLinear F A e, algebraMap_reducedTraceLinear F A e]
  let e' := e.toRingHom.comp (Algebra.TensorProduct.includeRight :
    A →ₐ[F] finiteGaloisSplittingField F A ⊗[F] A).toRingHom
  change (e' (x * y)).trace = (e' (y * x)).trace
  simpa only [map_mul] using Matrix.trace_mul_comm (e' x) (e' y)

@[simp] theorem adelicReducedTrace_tmul (r : R) (a : A) :
    adelicReducedTrace F A (r ⊗ₜ[F] a) = r * algebraMap F R (reducedTraceLinear F A a) := by
  simp [adelicReducedTrace, Algebra.smul_def, mul_comm]

theorem adelicReducedTrace_mul_comm (x y : B) :
    adelicReducedTrace F A (x * y) = adelicReducedTrace F A (y * x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | tmul s c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, adelicReducedTrace_tmul]
      rw [mul_comm r s, reducedTrace_mul_comm F A a c]
    | add y z hy hz => simp only [mul_add, add_mul, map_add, hy, hz]
  | add x z hx hz => simp only [mul_add, add_mul, map_add, hx, hz]

/-- The rational Gram matrix of the reduced-trace pairing in the scalar basis. -/
def traceGram : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j => reducedTraceLinear F A (b i * b j)

omit [NumberField F] in
private theorem traceGram_vecMul (x : A) (j : Fin d) :
    ((fun i => (b).repr x i) ᵥ* traceGram F A) j = reducedTraceLinear F A (x * b j) := by
  conv_rhs => rw [← (b).sum_repr x]
  simp only [Matrix.vecMul, dotProduct, traceGram, Matrix.of_apply, Finset.sum_mul, map_sum,
    Algebra.smul_mul_assoc, map_smul, smul_eq_mul]

private theorem traceGram_isUnit [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    IsUnit (traceGram F A) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  apply (Matrix.vecMulLinear (traceGram F A)).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  let x := (b).equivFun.symm v
  have hx (j : Fin d) : reducedTraceLinear F A (x * b j) = 0 := by
    rw [← traceGram_vecMul F A x j]
    change (((b).equivFun x) ᵥ* traceGram F A) j = 0
    rw [LinearEquiv.apply_symm_apply]
    exact congrFun hv j
  have hx' (y : A) : reducedTraceLinear F A (x * y) = 0 := by
    conv_lhs => rw [← (b).sum_repr y]
    simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul, hx, smul_zero,
      Finset.sum_const_zero]
  have hzero : x = 0 := by
    by_contra hn
    obtain ⟨u, hu⟩ := hdiv x hn
    have h := hx' (↑u⁻¹)
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, reducedTrace_one] at h
    have hp : reducedDegree F A ≠ 0 := (reducedNorm_degree_spec F A).1.ne'
    exact hp (Nat.cast_eq_zero.mp h)
  rw [← (b).equivFun.apply_symm_apply v]
  change (b).equivFun x = 0
  rw [hzero, map_zero]

/-- The rational reduced-trace Gram matrix, viewed in the adelic matrix group. -/
def adelicTraceGram [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) : AdelicGL F d :=
  AdelicGL.rational F d (traceGram_isUnit F A hdiv).unit

@[simp] theorem adelicTraceGram_apply [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (i j : Fin d) : (adelicTraceGram F A hdiv : Matrix (Fin d) (Fin d) R) i j =
      algebraMap F R (reducedTraceLinear F A (b i * b j)) := by
  change ((traceGram_isUnit F A hdiv).unit.val.map (algebraMap F R)) i j = _
  rw [(traceGram_isUnit F A hdiv).unit_spec]
  rfl

set_option maxHeartbeats 600000 in
/-- The trace pairing in the scalar basis is the row dot product with the Gram matrix. -/
theorem adelicReducedTrace_mul [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (x y : B) :
    adelicReducedTrace F A (y * x) =
      ∑ j, rowCoordinates F A x 0 j *
        (rowCoordinates F A y * (adelicTraceGram F A hdiv : Matrix (Fin d) (Fin d) R)) 0 j := by
  let c := (b).baseChange R
  have h (j : Fin d) : adelicReducedTrace F A (y * c j) =
      (rowCoordinates F A y * (adelicTraceGram F A hdiv : Matrix (Fin d) (Fin d) R)) 0 j := by
    conv_lhs => rw [← c.sum_repr y]
    simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, Matrix.mul_apply,
      rowCoordinates_apply, adelicTraceGram_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      adelicReducedTrace_tmul, smul_eq_mul]
  conv_lhs => rw [← c.sum_repr x]
  simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul, h, smul_eq_mul,
    rowCoordinates_apply, c]

local instance rowMeasurable : MeasurableSpace (RowVector F d) := borel _
local instance rowBorel : BorelSpace (RowVector F d) := ⟨rfl⟩

attribute [local instance] algebraTopology algebraBorel
local instance algebraBorelSpace : BorelSpace B := ⟨rfl⟩

/-- Scalar coordinates as a homeomorphism for the topology of the adelic algebra. -/
def rowHomeomorph : B ≃ₜ RowVector F d :=
  (rowCoordinates F A).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The reduced-trace Fourier transform is the row Fourier transform evaluated at the
trace-dual coordinates. -/
theorem fourier_eq_row [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (Φ : B → ℂ) (y : B) :
    fourier F A Φ y = fourierTransform F d (standardCharacter F)
      (Φ ∘ (rowCoordinates F A).symm)
      (rowCoordinates F A y * (adelicTraceGram F A hdiv : Matrix (Fin d) (Fin d) R)) := by
  have hm : MeasurableEmbedding (rowCoordinates F A).symm :=
    (rowHomeomorph F A).symm.measurableEmbedding
  unfold fourier additiveMeasure fourierTransform
  rw [hm.integral_map]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change Φ ((rowCoordinates F A).symm x) *
      standardCharacter F (adelicReducedTrace F A (y * (rowCoordinates F A).symm x)) = _
    congr 1
    apply congrArg (standardCharacter F)
    rw [adelicReducedTrace_mul F A hdiv, Equiv.apply_symm_apply]

end Langlands.Automorphic.DivisionZeta
