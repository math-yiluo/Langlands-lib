import Langlands.Algebra.RegularTrace
import Langlands.Global.RankinSelberg.EqualAnalyticPoisson

/-! # Poisson summation in the regular trace pairing -/

noncomputable section

open MeasureTheory NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Global.AdelicTracePoisson

open Langlands.Algebra RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

/-- Read the coordinates of a finite basis as a single matrix row. -/
private def rowCoordinates {K X : Type*} [CommRing K] [AddCommGroup X] [Module K X]
    {d : ℕ} (b : Module.Basis (Fin d) K X) : X ≃ₗ[K] Matrix (Fin 1) (Fin d) K where
  toFun x := Matrix.of fun _ j => b.equivFun x j
  invFun x := b.equivFun.symm (fun j => x 0 j)
  left_inv x := b.equivFun.symm_apply_apply x
  right_inv x := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change b.equivFun (b.equivFun.symm (fun j => x 0 j)) j = x 0 j
    rw [LinearEquiv.apply_symm_apply]
  map_add' x y := by
    ext i j
    change b.equivFun (x + y) j = b.equivFun x j + b.equivFun y j
    rw [map_add, Pi.add_apply]
  map_smul' c x := by
    ext i j
    change b.equivFun (c • x) j = c • b.equivFun x j
    rw [map_smul, Pi.smul_apply]

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] {d : ℕ} (b : Module.Basis (Fin d) F A)

local notation "A𝔸" => Adeles F ⊗[F] A

/-- The basis coordinates on the scalar extension of `A` to the adeles. -/
def coordinates : A𝔸 ≃ₗ[Adeles F] RowVector F d :=
  rowCoordinates (b.baseChange (Adeles F))

omit [FiniteDimensional F A] in
private theorem coordinates_one_tmul (x : A) :
    coordinates b ((1 : Adeles F) ⊗ₜ[F] x) = ratRow F d (rowCoordinates b x) := by
  ext i j
  change (b.baseChange (Adeles F)).equivFun ((1 : Adeles F) ⊗ₜ[F] x) j =
    algebraMap F (Adeles F) (b.equivFun x j)
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, _root_.Algebra.smul_def, mul_one]

private theorem regularTrace_one_tmul (x : A) :
    regularTrace (Adeles F) A𝔸 ((1 : Adeles F) ⊗ₜ[F] x) =
      algebraMap F (Adeles F) (regularTrace F A x) := by
  have h : LinearMap.mulLeft (Adeles F) ((1 : Adeles F) ⊗ₜ[F] x) =
      (LinearMap.mulLeft F x).baseChange (Adeles F) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    rw [LinearMap.mulLeft_apply, _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      LinearMap.baseChange_tmul, LinearMap.mulLeft_apply]
  rw [regularTrace_apply, h, LinearMap.trace_baseChange, regularTrace_apply]

/-- Fourier transform for the pairing `ψ(c · Tr(L_(y*x)))`. The measure is the pushforward
of the covolume-one measure on adelic rows under the inverse basis coordinates. -/
def traceFourier (c : Fˣ) (ψ : AddChar (Adeles F) ℂ) (Φ : A𝔸 → ℂ) (y : A𝔸) : ℂ :=
  ∫ X, Φ ((coordinates b).symm X) * ψ (algebraMap F (Adeles F) (c : F) *
    regularTrace (Adeles F) A𝔸 (y * (coordinates b).symm X)) ∂rectangleMeasure F 1 d

section Simple

variable [IsSimpleRing A]

/-- The rational frequency row representing the functional `x ↦ c · Tr(L_(y*x))`. -/
private def traceFrequency (c : Fˣ) : A ≃ RatRow F d :=
  (MulAction.toPerm c).trans
    ((regularTraceDual F A).toEquiv.trans (rowCoordinates b.dualBasis).toEquiv)

private theorem traceFrequency_apply (c : Fˣ) (y : A) (j : Fin d) :
    traceFrequency b c y 0 j = (c : F) * regularTrace F A (y * b j) := by
  change b.dualBasis.equivFun (regularTraceDual F A ((c : F) • y)) j = _
  rw [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr, regularTraceDual_apply,
    smul_mul_assoc, map_smul, smul_eq_mul]

private theorem trace_pairing_rational (c : Fˣ) (y : A) (x : A𝔸) :
    algebraMap F (Adeles F) (c : F) * regularTrace (Adeles F) A𝔸 (((1 : Adeles F) ⊗ₜ[F] y) * x) =
      ∑ j, coordinates b x 0 j * ratRow F d (traceFrequency b c y) 0 j := by
  let β := b.baseChange (Adeles F)
  conv_lhs => rw [← β.sum_repr x, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul]
  have hβ : β j = (1 : Adeles F) ⊗ₜ[F] b j := Module.Basis.baseChange_apply (Adeles F) b j
  rw [hβ, _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul]
  change _ = β.equivFun x j * algebraMap F (Adeles F) (traceFrequency b c y 0 j)
  rw [Module.Basis.equivFun_apply, traceFrequency_apply,
    map_mul (algebraMap F (Adeles F)), smul_eq_mul]
  ring

private theorem traceFourier_one_tmul (c : Fˣ) (ψ : AddChar (Adeles F) ℂ) (Φ : A𝔸 → ℂ) (y : A) :
    traceFourier b c ψ Φ ((1 : Adeles F) ⊗ₜ[F] y) =
      fourierTransform F d ψ (fun X => Φ ((coordinates b).symm X))
        (ratRow F d (traceFrequency b c y)) := by
  unfold traceFourier fourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  let x := (coordinates b).symm X
  change Φ x * ψ (algebraMap F (Adeles F) (c : F) *
    regularTrace (Adeles F) A𝔸 (((1 : Adeles F) ⊗ₜ[F] y) * x)) =
    Φ x * ψ (∑ j, X 0 j * ratRow F d (traceFrequency b c y) 0 j)
  have hx : coordinates b x = X := (coordinates b).apply_symm_apply X
  rw [trace_pairing_rational b c y x, hx]

end Simple

/-- Poisson summation for the rational lattice of a finite-dimensional simple algebra.
The scalar in front of the regular trace may be any nonzero rational scalar, including
`1 / n` for the reduced trace of a central simple algebra of degree `n`. -/
def AdelicTracePoissonStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSimpleRing A] (d : ℕ) (b : Module.Basis (Fin d) F A)
    (c : Fˣ) (ψ : AddChar (Adeles F) ℂ) (Φ : (Adeles F ⊗[F] A) → ℂ),
    IsStandardAdditiveCharacter F ψ →
    (fun X => Φ ((coordinates b).symm X)) ∈ schwartzBruhat F d →
    HasSum (fun y : A => traceFourier b c ψ Φ ((1 : Adeles F) ⊗ₜ[F] y))
      (∑' x : A, Φ ((1 : Adeles F) ⊗ₜ[F] x))

/-- Use ordinary adelic row Poisson summation and reindex the rational frequencies by
regular trace duality. -/
theorem adelicTracePoisson : AdelicTracePoissonStatement := by
  intro F A _ _ _ _ _ _ d b c ψ Φ hψ hΦ
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let f : RowVector F d → ℂ := fun X => Φ ((coordinates b).symm X)
  have hp := hasSum_poisson F d ψ hψ (Φ := f) hΦ
  have hq := (traceFrequency b c).hasSum_iff.mpr hp
  have hsum : (∑' C : RatRow F d, f (ratRow F d C)) =
      ∑' x : A, Φ ((1 : Adeles F) ⊗ₜ[F] x) := by
    rw [← (rowCoordinates b).toEquiv.tsum_eq (fun C => f (ratRow F d C))]
    congr 1
    funext x
    change Φ ((coordinates b).symm (ratRow F d (rowCoordinates b x))) = _
    rw [← coordinates_one_tmul b x, LinearEquiv.symm_apply_apply]
  rw [hsum] at hq
  simpa only [Function.comp_def, traceFourier_one_tmul] using hq

end Langlands.Global.AdelicTracePoisson
