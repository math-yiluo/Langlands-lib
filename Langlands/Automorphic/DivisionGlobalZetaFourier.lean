import Langlands.Automorphic.DivisionGlobalZetaFunctionalEquationStatement
import Langlands.Automorphic.SplitSimpleAlgebraGammaExists
import Langlands.Global.AdelicTracePoisson

/-! # The trace Fourier normalization of the global zeta integral -/

noncomputable section

open NumberField MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionZeta

open CentralSimple Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Langlands.Algebra

variable (F A : Type) [Field F] [NumberField F] [Ring A] [_root_.Algebra F A]
  [FiniteDimensional F A] [_root_.Algebra.IsCentral F A] [IsSimpleRing A]

local notation "B" => AdelicAlgebra F A
local notation "R" => Adeles F
local notation "b" => Module.finBasis F A
local notation "n" => reducedDegree F A

/-- In the regular trace pairing the required rational scale is `1/n`. -/
def inverseReducedDegree : Fˣ :=
  Units.mk0 ((n : F)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr (reducedDegree_pos F A).ne'))

omit [NumberField F] [_root_.Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] in
private theorem regularTrace_baseChange {S : Type} [CommRing S] [_root_.Algebra F S]
    (x : A) [FiniteDimensional F A] :
    regularTrace S (S ⊗[F] A) ((1 : S) ⊗ₜ[F] x) =
      algebraMap F S (regularTrace F A x) := by
  have h : LinearMap.mulLeft S ((1 : S) ⊗ₜ[F] x) =
      (LinearMap.mulLeft F x).baseChange S := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    rw [LinearMap.mulLeft_apply, _root_.Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply]
  rw [regularTrace_apply, h, LinearMap.trace_baseChange, regularTrace_apply]

omit [NumberField F] in
private theorem regularTrace_eq_degree_mul_reducedTrace (x : A) :
    regularTrace F A x = (n : F) * reducedTraceLinear F A x := by
  let L := finiteGaloisSplittingField F A
  let e := finiteGaloisSplittingChart F A
  apply (algebraMap F L).injective
  rw [map_mul, map_natCast, algebraMap_reducedTraceLinear F A e, ← regularTrace_baseChange F A]
  rw [regularTrace_apply, ← DivisionHeckeClass.SplitGamma.trace_mulLeft_algEquiv e,
    DivisionHeckeClass.SplitGamma.trace_mulLeft_matrix]

private theorem regularTrace_eq_degree_smul (x : B) :
    regularTrace R B x = (n : R) * adelicReducedTrace F A x := by
  have h : regularTrace R B = (n : R) • adelicReducedTrace F A := by
    apply ((b).baseChange R).ext
    intro i
    rw [Module.Basis.baseChange_apply]
    simp only [regularTrace_baseChange, regularTrace_eq_degree_mul_reducedTrace,
      LinearMap.smul_apply, smul_eq_mul, map_mul, map_natCast, adelicReducedTrace,
      LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      TensorProduct.AlgebraTensorModule.rid_tmul, _root_.Algebra.smul_def, mul_one]
  rw [h, LinearMap.smul_apply, smul_eq_mul]

/-- Scaling regular trace by the inverse reduced degree recovers the actual
adelic reduced trace used in the global zeta integral. -/
theorem scale_regularTrace_eq_adelicReducedTrace (x : B) :
    algebraMap F R (inverseReducedDegree F A : F) * regularTrace R B x =
      adelicReducedTrace F A x := by
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDegree_pos F A).ne'
  have hi : (inverseReducedDegree F A : F) * (n : F) = 1 := inv_mul_cancel₀ hn
  rw [regularTrace_eq_degree_smul F A x, ← mul_assoc, ← map_natCast (algebraMap F R) n,
    ← map_mul, hi, map_one, one_mul]

/-- The Fourier transform in the global functional equation is the scaled
regular-trace transform in the adelic Poisson theorem. -/
theorem fourier_eq_traceFourier (Φ : B → ℂ) :
    fourier F A Φ =
      AdelicTracePoisson.traceFourier b (inverseReducedDegree F A) (standardCharacter F) Φ := by
  let : TopologicalSpace B := algebraTopology F A
  let : MeasurableSpace B := algebraBorel F A
  let : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace (RowVector F (Module.finrank F A)) := borel _
  let : BorelSpace (RowVector F (Module.finrank F A)) := ⟨rfl⟩
  let E : B ≃ₜ RowVector F (Module.finrank F A) :=
    { toEquiv := rowCoordinates F A
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by
        change Continuous (fun X => rowCoordinates F A ((rowCoordinates F A).symm X))
        simp only [Equiv.apply_symm_apply]
        exact continuous_id) }
  funext y
  change (∫ x, Φ x * (CuspidalWhittaker.adelicCharacter F (adelicReducedTrace F A (y * x)) : ℂ)
      ∂Measure.map E.symm (rectangleMeasure F 1 (Module.finrank F A))) = _
  rw [E.symm.measurableEmbedding.integral_map]
  unfold AdelicTracePoisson.traceFourier
  apply integral_congr_ae
  filter_upwards [] with X
  rw [scale_regularTrace_eq_adelicReducedTrace, standardCharacter_apply]
  rfl

omit [FiniteDimensional F A] [_root_.Algebra.IsCentral F A] [IsSimpleRing A] in
/-- The complex-valued adelic character in the global zeta transform satisfies the
standard-character conditions of adelic Poisson summation. -/
theorem isStandardStandardCharacter : IsStandardAdditiveCharacter F (standardCharacter F) := by
  refine ⟨continuous_standardCharacter F, ?_, standardCharacter_algebraMap F, fun x => ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := CuspidalWhittaker.exists_adelicCharacter_ne_one F
    apply hx
    apply Subtype.ext
    exact congrArg (fun ψ : AddChar (Adeles F) ℂ => ψ x) h
  · rw [standardCharacter_apply]
    exact Circle.norm_coe _

/-- In the canonical scalar coordinates the reduced-trace Fourier transform
agrees with the regular-trace transform scaled by the inverse reduced degree. -/
def DivisionGlobalZetaFourierStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [_root_.Algebra F A]
    [FiniteDimensional F A] [_root_.Algebra.IsCentral F A] [IsSimpleRing A]
    (Φ : AdelicAlgebra F A → ℂ),
    fourier F A Φ =
      AdelicTracePoisson.traceFourier (Module.finBasis F A)
        (inverseReducedDegree F A) (standardCharacter F) Φ

theorem divisionGlobalZetaFourier : DivisionGlobalZetaFourierStatement := by
  intro F A _ _ _ _ _ _ _ Φ
  exact fourier_eq_traceFourier F A Φ

end Langlands.Automorphic.DivisionZeta
