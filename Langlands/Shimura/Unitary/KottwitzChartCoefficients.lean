import Langlands.Shimura.Unitary.KottwitzRelativeChart
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Evaluation of the relative chart in the original extension tensors -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

variable (i : FinitePlacesAbove E (rationalPrimePlace p)) (n : ℕ)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

attribute [local instance] FrobeniusExtension.relativeTopology completionModule liesOverPrime fibreTower
  FrobeniusExtension.upperScalarModule FrobeniusExtension.upperReduced FrobeniusExtension.upperArtinian

local notation "L" => D.scalarCoordinates.L
local notation "M" => UnramifiedUnitaryDatum.Coefficients (cmFibre i n hp)
local notation "N" => (M) ⊗[BaseField p] (L)
local notation "B" => fun w : W i => adicCompletion K (Subtype.val w)
local notation "C" => SimilitudeChartDatum.relative (chart E n hp D) i

/-- The upper field coordinates before distributing the product over the tensor. -/
def pack : (N) ≃+* (C).upper.M := by
  letI : IsArtinianRing (N) := D.upperArtinian (cmCoordinates i n hp)
  letI : IsReduced (N) := D.upperReduced (cmCoordinates i n hp)
  exact ChartFactors.coordinates (N)

/-- The tensor algebra at each original CM place, with the original extension field. -/
def upperCoefficients : (C).upper.M ≃+* ∀ w : W i, (B w) ⊗[BaseField p] D.field.Carrier := by
  classical
  exact (pack i n hp D).symm.trans
    ((Algebra.TensorProduct.comm (BaseField p) (M) (L)).toRingEquiv.trans
      ((Algebra.TensorProduct.piRight (BaseField p) (BaseField p) (L) (B)).toRingEquiv.trans
        (RingEquiv.piCongrRight fun w =>
          (Algebra.TensorProduct.comm (BaseField p) (L) (B w)).toRingEquiv.trans
            (Algebra.TensorProduct.congr (AlgEquiv.refl : (B w) ≃ₐ[BaseField p] (B w))
              D.scalarEquiv).toRingEquiv)))

theorem upperCoefficients_tmul (m : M) (s : L) (w : W i) :
    upperCoefficients i n hp D (pack i n hp D (m ⊗ₜ[BaseField p] s)) w =
      m w ⊗ₜ[BaseField p] D.scalarEquiv s := by
  unfold upperCoefficients
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rfl

theorem pack_extend (m : M) :
    pack i n hp D (m ⊗ₜ[BaseField p] (1 : L)) = (C).coefficientExtend m := rfl

theorem pack_scalar (s : L) :
    pack i n hp D ((1 : M) ⊗ₜ[BaseField p] s) =
      (C).upper.scalar ((chart E n hp D).tensor i (1 ⊗ₜ[BaseField p] s)) := by
  let e := D.relativeTensor (InertiaFixed.completion p i (lower_unramified E hp))
  change _ = pack i n hp D (CoefficientTensor.scalar (BaseField p) (Ev i) (M) (L)
    (e.symm (e (1 ⊗ₜ[BaseField p] s))))
  rw [AlgEquiv.symm_apply_apply, CoefficientTensor.scalar_tmul, map_one]

theorem pack_tmul (m : M) (s : L) :
    pack i n hp D (m ⊗ₜ[BaseField p] s) = (C).coefficientExtend m *
      (C).upper.scalar ((chart E n hp D).tensor i (1 ⊗ₜ[BaseField p] s)) := by
  rw [← pack_extend, ← pack_scalar, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

theorem pack_action (m : M) (s : L) :
    (C).coefficientAction (pack i n hp D (m ⊗ₜ[BaseField p] s)) =
      pack i n hp D (m ⊗ₜ[BaseField p] D.scalarGenerator s) := by
  refine (congrArg (C).coefficientAction (pack_tmul i n hp D m s)).trans ?_
  refine Eq.trans (map_mul (C).coefficientAction _ _) ?_
  refine Eq.trans ?_ (pack_tmul i n hp D m (D.scalarGenerator s)).symm
  exact congrArg₂ (· * ·) ((C).coefficientAction_extend m)
    (((C).coefficientAction_scalar _).trans (congrArg (C).upper.scalar
      ((chart E n hp D).tensor_generator i 1 s)))

theorem pack_conjugation (m : M) (s : L) :
    (C).upper.unitary.coefficientConjugation (pack i n hp D (m ⊗ₜ[BaseField p] s)) =
      pack i n hp D ((C).base.unitary.coefficientConjugation m ⊗ₜ[BaseField p] s) := by
  rfl

end Langlands.Shimura.KottwitzLocal.RelativeCM
