import Langlands.BaseChange.Unitary.CompletedQuadraticCoefficientChart
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Evaluations of the scalar-extended quadratic coefficients -/

noncomputable section

set_option autoImplicit false

open Topology ValuativeRel
open scoped TensorProduct
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- A trace-zero unit and the scalars span the quadratic coefficients when two is invertible. -/
theorem exists_scalar_add_traceZero (h₂ : IsUnit (2 : S)) (t : C.Mˣ)
    (ht : C.unitary.coefficientConjugation (t : C.M) = -(t : C.M)) (x : C.M) :
    ∃ a b : S, x = C.scalar a + C.scalar b * (t : C.M) := by
  let c := C.unitary.coefficientConjugation
  let r := C.scalar ((h₂.unit⁻¹ : Sˣ) : S)
  have hr : r * 2 = 1 := by
    change C.scalar (((h₂.unit⁻¹ : Sˣ) : S)) * 2 = 1
    rw [← map_ofNat C.scalar 2, ← map_mul]
    simpa only [h₂.unit_spec, map_one] using
      congrArg C.scalar (Units.inv_mul h₂.unit)
  have hi : c (↑(t⁻¹) : C.M) = -(↑(t⁻¹) : C.M) := by
    let cU := Units.map c.toMonoidHom
    have htu : cU t = -t := Units.ext ht
    have he := congrArg (fun u : C.Mˣ => (↑u : C.M)) (map_inv cU t)
    change c (↑(t⁻¹) : C.M) = (↑((cU t)⁻¹) : C.M) at he
    have hneg : (-t)⁻¹ = -(t⁻¹) := by
      apply mul_left_cancel (a := -t)
      rw [mul_inv_cancel]
      apply Units.ext
      simp
    rw [he, htu, hneg, Units.val_neg]
  have hrfix : c r = r := C.coefficientConjugation_scalar _
  obtain ⟨a, ha⟩ := (C.fixedCoefficients (r * (x + c x))).mp (by
    change c (r * (x + c x)) = _
    rw [map_mul, map_add, hrfix, C.coefficientConjugation_involutive]
    rw [add_comm (c x) x])
  obtain ⟨b, hb⟩ := (C.fixedCoefficients (r * (x - c x) * ↑(t⁻¹))).mp (by
    change c (r * (x - c x) * ↑(t⁻¹)) = _
    rw [map_mul, map_mul, map_sub, hrfix, C.coefficientConjugation_involutive, hi,
      ← neg_sub x (c x), mul_neg r, neg_mul_neg])
  refine ⟨a, b, ?_⟩
  rw [ha, hb, mul_assoc (r * (x - c x)), Units.inv_mul, mul_one, ← mul_add]
  have hx : x + c x + (x - c x) = 2 * x := by
    rw [two_mul]
    abel
  rw [hx, ← mul_assoc, hr, one_mul]

end SimilitudeModel

section Evaluations

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)
  (P : CompletedUnramifiedFieldChart F F)

local notation "K" => FractionRing (Integers F)

namespace CompletedQuadraticCoefficientChart

/-- Evaluate the tensor factors by the scalar map and the completed quadratic chart. -/
def extend (Q : CompletedQuadraticCoefficientChart D.base P)
    (s : D.extension.L →+* K)
    (hs : s.comp (algebraMap F D.extension.L) = P.embedding.fieldMap) : D.upper.M →+* K := by
  let : Algebra F K := P.embedding.fieldMap.toAlgebra
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  let s' : D.extension.L →ₐ[F] K := { s with commutes' := fun x => DFunLike.congr_fun hs x }
  let q' : D.base.M →ₐ[F] K := { Q.coordinate with commutes' := Q.map_scalar }
  exact (Algebra.TensorProduct.lift s' q' (fun _ _ => Commute.all _ _)).toRingHom.comp
    D.tensorCoordinates.symm.toRingHom

variable (Q : CompletedQuadraticCoefficientChart D.base P)

theorem extend_tmul (s : D.extension.L →+* K)
    (hs : s.comp (algebraMap F D.extension.L) = P.embedding.fieldMap) (a : D.extension.L) (b : D.base.M) :
    Q.extend D P s hs (D.upper.scalar a * D.coefficientExtend b) = s a * Q.coordinate b := by
  let : Algebra F D.base.M := D.base.scalar.toAlgebra
  rw [← D.tensorCoordinates_tmul]
  simp only [extend, RingHom.comp_apply]
  rw [show D.tensorCoordinates.symm.toRingHom (D.tensorCoordinates (a ⊗ₜ[F] b)) =
    a ⊗ₜ[F] b from D.tensorCoordinates.symm_apply_apply _]
  rfl

@[simp] theorem extend_scalar (s : D.extension.L →+* K)
    (hs : s.comp (algebraMap F D.extension.L) = P.embedding.fieldMap) (a : D.extension.L) :
    Q.extend D P s hs (D.upper.scalar a) = s a := by
  simpa only [map_one, mul_one] using Q.extend_tmul D P s hs a 1

@[simp] theorem extend_coefficientExtend (s : D.extension.L →+* K)
    (hs : s.comp (algebraMap F D.extension.L) = P.embedding.fieldMap) (b : D.base.M) :
    Q.extend D P s hs (D.coefficientExtend b) = Q.coordinate b := by
  simpa only [map_one, one_mul] using Q.extend_tmul D P s hs 1 b

/-- Scalar extension leaves the trace-zero unit anti-invariant. -/
theorem conjugate_extendedTraceZero :
    D.upper.unitary.coefficientConjugation (D.coefficientExtend (Q.traceZero : D.base.M)) =
      -D.coefficientExtend (Q.traceZero : D.base.M) := by
  rw [← D.coefficientExtend_conj, Q.conjugate_traceZero, map_neg]

theorem extend_action (s : D.extension.L →+* K)
    (hs : s.comp (algebraMap F D.extension.L) = P.embedding.fieldMap) (x : D.upper.M) :
    Q.extend D P s hs (D.coefficientAction x) =
      Q.extend D P (s.comp D.generator.toRingHom) (by
        apply RingHom.ext
        intro z
        change s (D.generator (algebraMap F _ z)) = P.embedding.fieldMap z
        rw [D.generator.commutes]
        exact DFunLike.congr_fun hs z) x := by
  have h₂ : IsUnit (2 : D.extension.L) :=
    (map_ofNat (algebraMap F D.extension.L) 2) ▸
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map (algebraMap F D.extension.L)
  obtain ⟨a, b, he⟩ := D.upper.exists_scalar_add_traceZero h₂
    (Units.map D.coefficientExtend.toMonoidHom Q.traceZero)
    (Q.conjugate_extendedTraceZero D P) x
  change x = D.upper.scalar a + D.upper.scalar b * D.coefficientExtend (Q.traceZero : D.base.M) at he
  rw [he]
  simp only [map_add, map_mul, D.coefficientAction_scalar, D.coefficientAction_extend,
    extend_scalar, extend_coefficientExtend, RingHom.comp_apply]
  rfl

end CompletedQuadraticCoefficientChart

end Evaluations

end Langlands.BaseChange.Unitary
