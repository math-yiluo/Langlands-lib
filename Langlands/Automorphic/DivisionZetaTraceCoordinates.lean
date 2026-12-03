import Langlands.Algebra.ReducedNormEvaluation
import Langlands.Algebra.RegularTrace
import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Automorphic.DivisionGlobalZetaFunctionalEquationStatement
import Langlands.Automorphic.SplitSimpleAlgebraGammaExists
import Langlands.Global.AdelicGroupLocalPoints

/-! # Scalar coordinates for the reduced-trace Fourier transform -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Algebra (regularTrace regularTrace_apply)
open Langlands.Global.RankinSelbergGlobal Langlands.Global.HeckeFunctionalEquation
open Langlands.GroupScheme Langlands.Automorphic.DivisionHeckeClass

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A
local notation "G" => FiniteAlgebraUnits.groupScheme b

/-- The frequency coordinates dual to the scalar basis in the reduced-trace pairing. -/
def traceFrequencyRow (y : B) : RowVector F d :=
  Matrix.of fun _ j => adelicReducedTrace F A (y * ((1 : Adeles F) ⊗ₜ[F] b j))

private theorem tracePairing_eq_row (y x : B) :
    adelicReducedTrace F A (y * x) =
      ∑ j, rowCoordinates F A x 0 j * traceFrequencyRow F A y 0 j := by
  let β := (b).baseChange (Adeles F)
  conv_lhs => rw [← β.sum_repr x, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul]
  change β.repr x j * adelicReducedTrace F A (y * β j) =
    β.equivFun x j * adelicReducedTrace F A (y * ((1 : Adeles F) ⊗ₜ[F] b j))
  rw [Module.Basis.baseChange_apply, Module.Basis.equivFun_apply]

/-- The reduced-trace Fourier transform is the row Fourier transform evaluated at the
frequency row for the reduced-trace pairing. -/
def DivisionZetaTraceCoordinateStatement : Prop :=
  ∀ (Φ : B → ℂ) (y : B), fourier F A Φ y =
    fourierTransform F d (standardGlobalAdditiveCharacter F).complex
      (fun X => Φ ((rowCoordinates F A).symm X)) (traceFrequencyRow F A y)

/-- The coordinate change carries the given additive measure to the row measure.
Expanding the trace pairing in the scalar basis gives the Fourier kernel. -/
theorem divisionZetaTraceCoordinate : DivisionZetaTraceCoordinateStatement F A := by
  intro Φ y
  let : TopologicalSpace B := algebraTopology F A
  let : MeasurableSpace B := algebraBorel F A
  let : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace (RowVector F d) := borel _
  let : BorelSpace (RowVector F d) := ⟨rfl⟩
  let e : B ≃ₜ RowVector F d :=
    { toEquiv := rowCoordinates F A
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by
        change Continuous (fun X => rowCoordinates F A ((rowCoordinates F A).symm X))
        simp only [Equiv.apply_symm_apply]
        exact continuous_id) }
  change (∫ x, Φ x * (CuspidalWhittaker.adelicCharacter F (adelicReducedTrace F A (y * x)) : ℂ)
      ∂Measure.map e.symm (rectangleMeasure F 1 d)) = _
  rw [e.symm.measurableEmbedding.integral_map]
  unfold fourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  change Φ (e.symm X) * (CuspidalWhittaker.adelicCharacter F
    (adelicReducedTrace F A (y * e.symm X)) : ℂ) = _
  rw [tracePairing_eq_row F A]
  change Φ (e.symm X) * (CuspidalWhittaker.adelicCharacter F
    (∑ j, e (e.symm X) 0 j * traceFrequencyRow F A y 0 j) : ℂ) = _
  rw [e.apply_symm_apply]
  rfl

omit [NumberField F] in
/-- Extension of the reduced trace to a scalar algebra. -/
def extendedReducedTrace (K : Type) [CommRing K] [Algebra F K] : (K ⊗[F] A) →ₗ[K] K :=
  (TensorProduct.AlgebraTensorModule.rid F K K).toLinearMap ∘ₗ (reducedTraceLinear F A).baseChange K

omit [NumberField F] in
@[simp] theorem extendedReducedTrace_tmul (K : Type) [CommRing K] [Algebra F K] (r : K) (x : A) :
    extendedReducedTrace F A K (r ⊗ₜ[F] x) = algebraMap F K (reducedTraceLinear F A x) * r := by
  simp only [extendedReducedTrace, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]

/-- Evaluation of the full adelic algebra at a completion. -/
def evalAlgebra (i : Place F) : B →ₐ[F] (placeCompletion F i ⊗[F] A) :=
  Algebra.TensorProduct.map (adeleProjection F i) (AlgHom.id F A)

omit [Algebra.IsCentral F A] in
/-- Scalar basis coordinates commute with evaluation at every completion. -/
theorem adeleProjection_rowCoordinates (i : Place F) (x : B) (j : Fin d) :
    adeleProjection F i (rowCoordinates F A x 0 j) =
      ((b).baseChange (placeCompletion F i)).equivFun (evalAlgebra F A i x) j := by
  change adeleProjection F i (((b).baseChange (Adeles F)).equivFun x j) = _
  simpa only [Module.Basis.equivFun_apply, evalAlgebra] using
    (ReducedNorm.coordinates_naturality b (adeleProjection F i) x j).symm

omit [Algebra.IsCentral F A] in
/-- Evaluating an adelic group point as an algebra tensor gives its local unit. -/
theorem evalAlgebra_adelicUnitEquiv (i : Place F) (g : AdelicGroupPoints F G) :
    evalAlgebra F A i (adelicUnitEquiv F A g).val =
      (FiniteAlgebraUnits.affinePointsEquiv b (placeCompletion F i) (atPlace F G i g)).val := by
  let e := CommAlgCat.ofHom (adeleProjection F i)
  exact (congrArg Units.val (FiniteAlgebraUnits.affinePointsEquiv_naturality b e g)).symm

/-- The trace extended to the full adeles specializes to the trace extended to a completion. -/
theorem eval_adelicReducedTrace (i : Place F) (x : B) :
    adeleProjection F i (adelicReducedTrace F A x) =
      extendedReducedTrace F A (placeCompletion F i) (evalAlgebra F A i x) := by
  change adeleProjection F i (extendedReducedTrace F A (Adeles F) x) = _
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [evalAlgebra, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      extendedReducedTrace_tmul, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Each component of the trace frequency row uses only the corresponding local tensor. -/
theorem adeleProjection_traceFrequencyRow (i : Place F) (y : B) (j : Fin d) :
    adeleProjection F i (traceFrequencyRow F A y 0 j) =
      extendedReducedTrace F A (placeCompletion F i)
        (evalAlgebra F A i y * ((1 : placeCompletion F i) ⊗ₜ[F] b j)) := by
  change adeleProjection F i (adelicReducedTrace F A (y * ((1 : Adeles F) ⊗ₜ[F] b j))) = _
  rw [eval_adelicReducedTrace, map_mul]
  simp only [evalAlgebra, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

omit [NumberField F] [Algebra.IsCentral F A] [IsSimpleRing A] in
private theorem regularTrace_baseChange_tmul {K : Type} [CommRing K] [Algebra F K] (x : A) :
    regularTrace K (K ⊗[F] A) ((1 : K) ⊗ₜ[F] x) = algebraMap F K (regularTrace F A x) := by
  have h : LinearMap.mulLeft K ((1 : K) ⊗ₜ[F] x) = (LinearMap.mulLeft F x).baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply]
  rw [regularTrace_apply, h, LinearMap.trace_baseChange, regularTrace_apply]

omit [NumberField F] in
private theorem regularTrace_eq_degree_mul_reducedTrace (x : A) :
    regularTrace F A x = (reducedDegree F A : F) * reducedTraceLinear F A x := by
  let K := finiteGaloisSplittingField F A
  let e := finiteGaloisSplittingChart F A
  apply (algebraMap F K).injective
  rw [map_mul, map_natCast, algebraMap_reducedTraceLinear F A e, ← regularTrace_baseChange_tmul]
  rw [regularTrace_apply, ← SplitGamma.trace_mulLeft_algEquiv e, SplitGamma.trace_mulLeft_matrix]

omit [NumberField F] in
/-- The extended trace is the trace divided by the degree on a characteristic-zero
scalar extension. This is the trace in the local simple-algebra zeta integrals. -/
theorem extendedReducedTrace_eq_reducedTraceOf (K : Type) [Field K] [CharZero K] [Algebra F K]
    (x : K ⊗[F] A) :
    extendedReducedTrace F A K x = reducedTraceOf (F := K) (reducedDegree F A) x := by
  let n := reducedDegree F A
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDegree_pos F A).ne'
  have h : regularTrace K (K ⊗[F] A) = (n : K) • extendedReducedTrace F A K := by
    apply ((b).baseChange K).ext
    intro j
    rw [Module.Basis.baseChange_apply]
    simp only [regularTrace_baseChange_tmul, regularTrace_eq_degree_mul_reducedTrace,
      extendedReducedTrace_tmul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_natCast, mul_one, n]
  rw [reducedTraceOf]
  change _ = (n : K)⁻¹ * regularTrace K (K ⊗[F] A) x
  rw [h, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end Langlands.Automorphic.DivisionZeta
