import Langlands.Shimura.Unitary.KottwitzUpperModel

/-! # The unramified relative similitude datum over a single multiplier field -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

open NumberField Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified KottwitzDual

attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra
open _root_.Topology ChartFactors

variable {p l n : ℕ} [Fact p.Prime]
namespace FrobeniusExtension
universe u v w
variable (D : FrobeniusExtension.{v} p l) {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F]
    [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F] (hF : InertiaFixed p F)

local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
local instance (G : PadicField.{v} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

local notation "L" => D.scalarCoordinates.L
local notation "R" => F ⊗[BaseField p] (L)


variable (Q : QuadraticUnitaryCoordinates.{w,w} F n) [∀ i, Algebra (BaseField p) (Q.U.B i)]
    [∀ i, IsScalarTower (BaseField p) F (Q.U.B i)] [∀ i, Module.Finite (BaseField p) (Q.U.B i)]
    (hB : ∀ i, InertiaFixed p (Q.U.B i))

local notation "M" => Q.U.Coefficients
local notation "N" => (M) ⊗[BaseField p] (L)
local notation "φ" => (Algebra.TensorProduct.includeLeft : (M) →ₐ[BaseField p] (N))
local notation "ιₛ" => CoefficientTensor.scalar (BaseField p) F (M) (L)

attribute [local instance] upperScalarModule upperReduced upperArtinian relativeTopology

/-- The extension of coefficients in field coordinates. -/
def upperExtension (hB : ∀ i, InertiaFixed p (Q.U.B i)) :
    (M) →+* (D.upperUnitary Q hB).Coefficients :=
  (coordinates (N)).toRingHom.comp (φ).toRingHom

omit [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F] in
theorem upper_component (i : (D.upperUnitary Q hB).W) :
    ∃ (j : Q.U.W) (g : Q.U.B j →+* (D.upperUnitary Q hB).B i),
      ∀ x, D.upperExtension Q hB x i = g (x j) :=
  exists_component_evaluation ((Pi.evalRingHom _ i).comp (D.upperExtension Q hB))

local instance upperTopology (hB : ∀ i, InertiaFixed p (Q.U.B i)) :
    TopologicalSpace (D.upperUnitary Q hB).Coefficients := by
  let (i : Index (N)) := (data p (N) i).topology
  exact inferInstanceAs (TopologicalSpace (∀ i : Index (N), FieldAt (N) i))

omit [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F] in
theorem upper_extend_closed [∀ i, ContinuousSMul (BaseField p) (Q.U.B i)] :
    IsClosedEmbedding (D.upperExtension Q hB) :=
  closed_to_coordinates (φ) (Algebra.TensorProduct.includeLeft_injective (A := (M))
    (S := BaseField p) (algebraMap (BaseField p) (L)).injective)

theorem upper_extend_scalar (x : F) : D.upperExtension Q hB (algebraMap F (M) x) =
    D.upperScalar Q hF hB (algebraMap F (D.relativeScalars hF).L x) := by
  change _ = coordinates (N) ((ιₛ) ((D.relativeTensor hF).symm (algebraMap F _ x)))
  rw [AlgEquiv.commutes]
  rfl

private def tensorTransport (C : SimilitudeModel F n) (S : Type*) [CommRing S] [Algebra F S]
    (A : Type*) [CommRing A] [Algebra F A] (e : C.M ≃+* A)
    (he : ∀ a, e (C.scalar a) = algebraMap F A a) :
    letI := C.scalar.toAlgebra
    (S ⊗[F] C.M) ≃+* (S ⊗[F] A) := by
  let := C.scalar.toAlgebra
  let f : C.M ≃ₐ[F] A := { toRingEquiv := e, commutes' := he }
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[F] S) f).toRingEquiv

/-- The tensor coordinates for extension along the relative scalar algebra. -/
def upperTensor (hF : InertiaFixed p F) (hB : ∀ i, InertiaFixed p (Q.U.B i)) :
    ((D.relativeScalars hF).L ⊗[F] Q.base.M) ≃+* (D.upperUnitary Q hB).Coefficients :=
    ((Algebra.TensorProduct.congr (D.relativeTensor hF).symm
      (AlgEquiv.refl : (M) ≃ₐ[F] (M))).toRingEquiv.trans
      ((CoefficientTensor.tensor (BaseField p) F (M) (L)).trans (coordinates (N))))

theorem upperTensor_tmul (s : (D.relativeScalars hF).L) (m : Q.base.M) :
    D.upperTensor Q hF hB (s ⊗ₜ[F] m) = D.upperScalar Q hF hB s * D.upperExtension Q hB m := by
  change coordinates (N) (CoefficientTensor.tensor (BaseField p) F (M) (L)
    ((D.relativeTensor hF).symm s ⊗ₜ[F] m)) = _
  rw [CoefficientTensor.tensor_tmul, map_mul]
  rfl

/-- A relative similitude datum over one unramified multiplier field. -/
abbrev relativeDatum (hF : InertiaFixed p F) (hB : ∀ i, InertiaFixed p (Q.U.B i))
    [∀ i, ContinuousSMul (BaseField p) (Q.U.B i)] :
    UnramifiedSimilitudeDatum.{w,w,max w v,max w v,max u v,max u v} F n where
  base := Q.base
  quadratic := Q.datum.quadratic
  extension := D.relativeScalars hF
  degree := l
  generator := D.relativeGenerator hF
  cyclic := D.relativeGenerator_cyclic hF
  upper := D.upperModel Q hF hB
  coefficientExtend := D.upperExtension Q hB
  componentSource i := (D.upper_component Q hB i).choose
  componentExtend i := (D.upper_component Q hB i).choose_spec.choose
  coefficientExtend_apply x i := (D.upper_component Q hB i).choose_spec.choose_spec x
  coefficientExtend_closed := D.upper_extend_closed Q hB
  coefficientExtend_conj x := congrArg (coordinates (N)) (D.upper_involution_extend Q x).symm
  coefficientExtend_scalar := D.upper_extend_scalar hF Q hB
  tensorCoordinates := (tensorTransport Q.base (D.relativeScalars hF).L (M)
    (RingEquiv.refl _) (fun _ => rfl)).trans (D.upperTensor Q hF hB)
  tensorCoordinates_tmul s m := D.upperTensor_tmul hF Q hB s m

end FrobeniusExtension
end Langlands.Shimura.KottwitzLocal
