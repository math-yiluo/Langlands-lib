import Langlands.Endoscopy.Weighted.DiagonalPlace
import Langlands.Endoscopy.Weighted.AuxiliaryMonodromy

/-! # Elliptic monodromy from prescribed coordinates on a diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviQuotientChart.AuxiliaryValue
open Ngo Nonstandard MvPolynomial

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {R : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U]
  {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S R}
  {k K : Type u} [Field k] [Field K] [Finite K] [Algebra k K]
  {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Finite L]
  (a : C.AuxiliaryValue k K L) (T : ToralGenerators k R)

local notation "I" => Fin (Module.finrank ℤ U)

/-- Values of the homogeneous generators to prescribe at the auxiliary branch. -/
def coordinates : Fin (Module.finrank ℤ U) → K :=
  fun i => a.value (T.equiv (X i))

@[simp] theorem point_coordinates : InvariantCoordinates.point T (a.coordinates T) = a.value :=
  InvariantCoordinates.point_values T a.value

theorem aeval_coordinates (f : MvPolynomial I k) :
    aeval (a.coordinates T) f = a.value (T.equiv f) := by
  have h : aeval (a.coordinates T) = a.value.comp T.equiv.toAlgHom := by
    ext i
    rw [aeval_X]
    rfl
  rw [h]
  rfl

theorem aeval_action {Γ : Type*} [Group Γ] (δ : Γ →* R.Aut) (g : Γ)
    (f : toralInvariants k R) :
    aeval (a.coordinates T) (InvariantCoordinates.action T δ g (T.equiv.symm f)) =
      a.value (invariantTransport k R (δ g) f) := by
  rw [aeval_coordinates, InvariantCoordinates.action_apply, T.equiv.apply_symm_apply,
    T.equiv.apply_symm_apply]

theorem aeval_discriminant [Finite ι] {Γ : Type*} [Group Γ] (δ : Γ →* R.Aut) (g : Γ) :
    aeval (a.coordinates T) (InvariantCoordinates.action T δ g
      (T.equiv.symm (rootDiscriminant k R))) ≠ 0 := by
  rw [aeval_action, invariantTransport_discriminant]
  exact a.discriminant

variable [Finite ι] [Finite k] {n : ℕ} [NeZero n] {P : DiagonalPencil k K n}
  {s : Bool} {o : P.FibrePoint s}
  (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [Algebra (P.rationalPatch s) F] [Algebra (P.rationalPatch s) Ω]
  [IsScalarTower (P.rationalPatch s) F Ω] [IsScalarTower k (P.rationalPatch s) Ω]
  [IsFractionRing (P.rationalPatch s) F] [IsGalois F Ω] [IsSepClosed Ω]

/-- Matching the auxiliary constants of the generators at a free point suffices
for elliptic monodromy at the generic point of the descended chart. -/
theorem monodromy_of_coordinates (ho : o.Free)
    (hW : IsUnit (Nat.card D.datum.weylGroup : k)) {x : I → P.rationalPatch s}
    (hx : ∀ i, o.val (x i).val = a.coordinates T i) :
    C.EllipticMonodromy F Ω
      (InvariantCoordinates.point T (fun i => algebraMap (P.rationalPatch s) Ω (x i))) := by
  let b : toralInvariants k R →ₐ[k] P.rationalPatch s := (aeval x).comp T.equiv.symm.toAlgHom
  have hb (i : I) : b (T.equiv (X i)) = x i := by simp [b]
  have hr : o.residue.comp b = a.value := by
    apply InvariantCoordinates.point_ext T
    intro i
    rw [AlgHom.comp_apply, hb]
    exact hx i
  have he : (IsScalarTower.toAlgHom k (P.rationalPatch s) Ω).comp b =
      InvariantCoordinates.point T (fun i => algebraMap (P.rationalPatch s) Ω (x i)) := by
    apply InvariantCoordinates.point_ext T
    intro i
    rw [AlgHom.comp_apply, hb, InvariantCoordinates.point_generator]
    rfl
  rw [← he]
  exact a.monodromy F Ω o.residue ho.residue_surjective hW hr

end Langlands.Endoscopy.Weighted.LeviQuotientChart.AuxiliaryValue
