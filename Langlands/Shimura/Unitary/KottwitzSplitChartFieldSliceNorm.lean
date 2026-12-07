import Langlands.Shimura.Unitary.KottwitzSplitChartFieldOrbitalDescent

/-! # The norm of a fixed-algebra slice point -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

/-- Left multiplication by a twisted-stabilizer element multiplies the cyclic norm
by the corresponding power of that element. -/
theorem cyclicNorm_mul_left_of_sigmaCentralizer
    {F E : Type*} [Field F] [CommRing E] [Algebra F E] {n : ℕ}
    (σ : E ≃ₐ[F] E) (l : ℕ) (δ v : GeneralLinear n E) (hv : v ∈ sigmaCentralizer σ n δ) :
    cyclicNorm σ l (v * δ) = v ^ l * cyclicNorm σ l δ := by
  have hv' := (mem_sigmaCentralizer σ n δ v).mp hv
  have hcomm (k : ℕ) :
      v * cyclicNorm σ k δ = cyclicNorm σ k δ * entrywiseAut (σ ^ k) n v := by
    have h := cyclicNorm_twistedConj σ k v δ
    rw [hv'] at h
    calc
      _ = v * (v⁻¹ * cyclicNorm σ k δ * entrywiseAut (σ ^ k) n v) :=
        congrArg (fun x : GeneralLinear n E => v * x) h
      _ = _ := by group
  induction l with
  | zero => simp [cyclicNorm_zero]
  | succ k ih =>
    rw [cyclicNorm_succ, ih, map_mul, cyclicNorm_succ, pow_succ]
    calc
      _ = v ^ k * (cyclicNorm σ k δ * entrywiseAut (σ ^ k) n v) *
          entrywiseAut (σ ^ k) n δ := by group
      _ = _ := by rw [← hcomm k]; group

end Langlands.BaseChange

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.Unramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  factorTopology factor_isModuleTopology factor_isTopologicalRing

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable {q : FinitePlacesAbove K (rationalPrimePlace p)}
variable {e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier

/-- The field norm of a slice point: the zeroth field coordinate of the cyclic norm of
the tensor slice point `fieldSliceLift z u`, taken over the full tensor cycle. -/
def fieldSliceNorm (z : GeneralLinear n R) (u : (C.fieldFixedAlgebra z)ˣ) :
    GeneralLinear n (PadicField.Carrier (factorField D q e)) :=
  C.groupEquiv
    (cyclicNorm (factorFrobeniusOver D q) ((C.tailLength + 1) * C.degree)
      (C.fieldSliceLift z u)) 0

/-- The zeroth field coordinate of the norm of the tensor slice point is the
original field norm multiplied by the power of the fixed-algebra unit. -/
theorem fieldSliceNorm_eq (z : GeneralLinear n R) (u : (C.fieldFixedAlgebra z)ˣ) :
    C.fieldSliceNorm z u =
    C.fieldUnitEmbedding z u ^ C.degree * cyclicNorm C.frobenius C.degree (C.orderedProduct z) := by
  unfold fieldSliceNorm
  let v := C.fieldUnitEmbedding z u
  let y := C.orderedProduct z
  have hu : v.val ∈ adjointFixedAlgebra (twistedAdjointAlgEquiv C.frobenius y) := u.val.property
  have hv := (mem_adjointFixedAlgebra_matrix_units C.frobenius y v).mp hu
  have hstab : v ∈ sigmaCentralizer C.frobenius n y := by
    apply (mem_sigmaCentralizer C.frobenius n y v).mpr
    rw [mul_assoc, ← hv, ← mul_assoc, inv_mul_cancel, one_mul]
  calc
    _ = cyclicNorm C.frobenius C.degree (C.orderedProduct (C.fieldSliceLift z u)) :=
      cyclicProductGLCoordinates_norm_zero C.algebraEquiv C.continuous_toFun
        C.continuous_invFun C.shift C.wrap C.degree (C.fieldSliceLift z u)
    _ = _ := by
      rw [orderedProduct_fieldSliceLift]
      exact cyclicNorm_mul_left_of_sigmaCentralizer C.frobenius C.degree y v hstab

end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
