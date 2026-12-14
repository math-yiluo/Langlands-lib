import Langlands.Shimura.Unitary.KottwitzUpperModel
import Langlands.Shimura.Unitary.KottwitzRelativeScalars

/-! # Unramified similitude data from an independent cyclic étale algebra -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

open Langlands.Shimura Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzDual
open scoped TensorProduct
open _root_.Topology ChartFactors

namespace Langlands.BaseChange.Unitary.EtaleExtension

attribute [local instance] splitGeometricBaseAlgebra

variable {p n l : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F]
  [Module.Finite (BaseField p) F]


section Tensor

variable {S T : Type} [CommRing S] [CommRing T] [Algebra F S] [Algebra F T]
  [Algebra (BaseField p) S] [Algebra (BaseField p) T] [IsScalarTower (BaseField p) F S] [IsScalarTower (BaseField p) F T]

omit [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [Module.Finite (BaseField p) F] in
theorem inertia_tensor (F : Type) [Field F] [Algebra (BaseField p) F] [Algebra F S] [Algebra F T]
    [IsScalarTower (BaseField p) F S] [IsScalarTower (BaseField p) F T]
    (hs : InertiaFixed p S) (ht : InertiaFixed p T) : InertiaFixed p (S ⊗[F] T) := by
  intro e γ hγ x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s t =>
    let i := (Algebra.TensorProduct.includeLeft : S →ₐ[F] S ⊗[F] T).restrictScalars (BaseField p)
    let j := (Algebra.TensorProduct.includeRight : T →ₐ[F] S ⊗[F] T).restrictScalars (BaseField p)
    rw [show s ⊗ₜ[F] t = i s * j t by simp [i,j], map_mul, map_mul]
    exact congrArg₂ (· * ·) (hs (e.comp i) γ hγ s) (ht (e.comp j) γ hγ t)

end Tensor

variable (Q : QuadraticUnitaryCoordinates.{0,0} F n) (P : UnramifiedEtaleCoordinates.{0,0} F)
  [∀ i, Algebra (BaseField p) (Q.U.B i)] [∀ i, IsScalarTower (BaseField p) F (Q.U.B i)]
  [∀ i, Algebra (BaseField p) (P.B i)] [∀ i, IsScalarTower (BaseField p) F (P.B i)]
  (hQ : ∀ i, InertiaFixed p (Q.U.B i)) (hP : ∀ i, InertiaFixed p (P.B i))

local notation "M" => Q.U.Coefficients
local notation "N" => P.L ⊗[F] (M)
local notation "ιₛ" => (Algebra.TensorProduct.includeLeft : P.L →ₐ[F] (N))
local notation "φ" => (Algebra.TensorProduct.includeRight : (M) →ₐ[F] (N))
local notation "τ" => Algebra.TensorProduct.congr (AlgEquiv.refl : P.L ≃ₐ[F] P.L) Q.σ

local instance upperReduced : IsReduced (N) := by
  let : Algebra.FormallyEtale F (M) := Q.cyclic.formallyEtale
  let : Algebra.FormallyEtale F P.L :=
    (Algebra.FormallyEtale.pi_iff P.B).mpr fun i => Algebra.FormallyEtale.of_isSeparable _ _
  let : Algebra.FormallyUnramified F (N) := Algebra.FormallyUnramified.comp F P.L (N)
  exact Algebra.FormallyUnramified.isReduced_of_field F (N)

local instance upperArtinian : IsArtinianRing (N) := IsArtinianRing.of_finite F _
local instance upperFinite : Module.Finite (BaseField p) (N) := Module.Finite.trans F _

theorem involutive (x : N) : (τ) ((τ) x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s m =>
    change s ⊗ₜ[F] Q.σ (Q.σ m) = _
    rw [Q.σ_involutive]

theorem conjugate (x : M) : (τ) ((φ) x) = (φ) (Q.U.coefficientConjugation x) := by
  rw [← Q.conjugation]
  rfl

theorem fixed (x : N) : (τ) x = x ↔ x ∈ Set.range (ιₛ) := by
  constructor
  · intro hx
    have tr (z : N) : ∃ t, (ιₛ) t = z + (τ) z := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb =>
        obtain ⟨r, hr⟩ := ha
        obtain ⟨s, hs⟩ := hb
        exact ⟨r+s, by rw [map_add, hr, hs, map_add]; abel⟩
      | tmul s m =>
        obtain ⟨a, ha⟩ := Q.cyclic.2.2.2.2 (m + Q.σ m) (by
          rw [map_add, Q.σ_involutive, add_comm])
        refine ⟨a • s, ?_⟩
        change (a • s) ⊗ₜ[F] (1 : M) = s ⊗ₜ[F] m + s ⊗ₜ[F] Q.σ m
        rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha, TensorProduct.tmul_add]
    obtain ⟨t, ht⟩ := tr x
    refine ⟨(2 : F)⁻¹ • t, ?_⟩
    rw [map_smul, ht, hx, ← two_smul F, inv_smul_smul₀ two_ne_zero]
  · rintro ⟨t,rfl⟩
    change t ⊗ₜ[F] Q.σ 1 = t ⊗ₜ[F] (1 : M)
    rw [map_one]

/-- The antidiagonal unitary model on the field factors of the tensor product. -/
abbrev unitary (hQ : ∀ i, InertiaFixed p (Q.U.B i)) (hP : ∀ i, InertiaFixed p (P.B i)) :
    UnramifiedUnitaryDatum.{0,0} n :=
  ChartFactors.unitary (inertia_tensor F (InertiaFixed.pi hP) (InertiaFixed.pi hQ))
    ((τ).restrictScalars (BaseField p)) (involutive Q P) Q.U (φ).toRingHom (conjugate Q P)

/-- The multiplier algebra enters through the left tensor factor. -/
def upperScalar (hQ : ∀ i, InertiaFixed p (Q.U.B i)) (hP : ∀ i, InertiaFixed p (P.B i)) :
    P.L →+* (unitary Q P hQ hP).Coefficients :=
  (coordinates (N)).toRingHom.comp (ιₛ).toRingHom

theorem upper_fixed (x : (unitary Q P hQ hP).Coefficients) :
    (unitary Q P hQ hP).coefficientConjugation x = x ↔ x ∈ Set.range (upperScalar Q P hQ hP) := by
  obtain ⟨y,rfl⟩ := (coordinates (N)).surjective x
  change coordinates (N) ((τ) y) = coordinates (N) y ↔ _
  rw [(coordinates (N)).injective.eq_iff, fixed]
  exact exists_congr fun s => (coordinates (N)).injective.eq_iff.symm

/-- Extension of the quadratic algebra through the right tensor factor. -/
def upperExtension (hQ : ∀ i, InertiaFixed p (Q.U.B i)) (hP : ∀ i, InertiaFixed p (P.B i)) :
    (M) →+* (unitary Q P hQ hP).Coefficients :=
  (coordinates (N)).toRingHom.comp (φ).toRingHom

theorem upper_component (i : (unitary Q P hQ hP).W) :
    ∃ (j : Q.U.W) (g : Q.U.B j →+* (unitary Q P hQ hP).B i),
      ∀ x, upperExtension Q P hQ hP x i = g (x j) :=
  exists_component_evaluation ((Pi.evalRingHom _ i).comp (upperExtension Q P hQ hP))

theorem upper_extend_scalar (x : F) : upperExtension Q P hQ hP (algebraMap F (M) x) =
    upperScalar Q P hQ hP (algebraMap F P.L x) := by
  apply congrArg (coordinates (N))
  exact ((φ).commutes x).trans ((ιₛ).commutes x).symm

private def tensorTransport (C : SimilitudeModel F n) (S : Type*) [CommRing S] [Algebra F S]
    (A : Type*) [CommRing A] [Algebra F A] (e : C.M ≃+* A)
    (he : ∀ a, e (C.scalar a) = algebraMap F A a) :
    letI := C.scalar.toAlgebra
    (S ⊗[F] C.M) ≃+* (S ⊗[F] A) := by
  let := C.scalar.toAlgebra
  let f : C.M ≃ₐ[F] A := { toRingEquiv := e, commutes' := he }
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[F] S) f).toRingEquiv

theorem upperTensor_tmul (s : P.L) (m : M) :
    coordinates (N) (s ⊗ₜ[F] m) = upperScalar Q P hQ hP s * upperExtension Q P hQ hP m := by
  rw [show s ⊗ₜ[F] m = (ιₛ) s * (φ) m by simp, map_mul]
  rfl

variable [∀ i, Module.Finite (BaseField p) (Q.U.B i)] [∀ i, Module.Finite (BaseField p) (P.B i)]
    [∀ i, ContinuousSMul (BaseField p) (Q.U.B i)] [∀ i, ContinuousSMul (BaseField p) (P.B i)]

/-- The standard antidiagonal form in upper coordinates. -/
abbrev upperModel (hQ : ∀ i, InertiaFixed p (Q.U.B i)) (hP : ∀ i, InertiaFixed p (P.B i)) :
    SimilitudeModel.{0,0} P.L n where
  unitary := unitary Q P hQ hP
  scalar := upperScalar Q P hQ hP
  scalar_closedEmbedding := closed_to_coordinates ((ιₛ).restrictScalars (BaseField p))
    (Algebra.TensorProduct.includeLeft_injective (A := P.L) (S := F) (algebraMap F (M)).injective)
  fixedCoefficients := upper_fixed Q P hQ hP
  standardForm w i j := by
    change ((if i.rev = j then 1 else 0 : (data p (N) w).Integers) : FieldAt (N) w) = _
    split_ifs <;> simp

/-- Extend the quadratic unitary model by the cyclic étale algebra with generator `g`. -/
abbrev datum (hQ : ∀ i, InertiaFixed p (Q.U.B i)) (hP : ∀ i, InertiaFixed p (P.B i))
    (g : P.L ≃ₐ[F] P.L) (hg : IsCyclicAlgebra g l) :
    UnramifiedSimilitudeDatum.{0,0,0,0,0,0} F n where
  base := Q.base
  quadratic := Q.datum.quadratic
  extension := P
  degree := l
  generator := g
  cyclic := hg
  upper := upperModel Q P hQ hP
  coefficientExtend := upperExtension Q P hQ hP
  componentSource i := (upper_component Q P hQ hP i).choose
  componentExtend i := (upper_component Q P hQ hP i).choose_spec.choose
  coefficientExtend_apply x i := (upper_component Q P hQ hP i).choose_spec.choose_spec x
  coefficientExtend_closed := by
    let : Nontrivial P.L := Module.finrank_pos_iff.mp (hg.2.1.symm ▸ hg.pos)
    exact closed_to_coordinates ((φ).restrictScalars (BaseField p))
      (Algebra.TensorProduct.includeRight_injective (B := (M)) (algebraMap F P.L).injective)
  coefficientExtend_conj x := congrArg (coordinates (N)) (conjugate Q P x).symm
  coefficientExtend_scalar := upper_extend_scalar Q P hQ hP
  tensorCoordinates := (tensorTransport Q.base P.L (M) (RingEquiv.refl _) (fun _ => rfl)).trans
    (coordinates (N))
  tensorCoordinates_tmul s m := upperTensor_tmul Q P hQ hP s m

end Langlands.BaseChange.Unitary.EtaleExtension
