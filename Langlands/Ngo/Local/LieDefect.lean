import Langlands.Ngo.Local.CameralNormalization
import Langlands.Representation.InvariantQuotient

/-! # The invariant Lie tensor of the normalization quotient -/

noncomputable section
set_option autoImplicit false

universe u v z t

open scoped TensorProduct
open Langlands.Representation

namespace Langlands.Ngo.Local

/-- The linear action on a cover algebra, forgetting the multiplication. -/
def coverRepresentation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {W : Type t} [Group W] (ρ : W →* (B →ₐ[R] B)) : _root_.Representation R W B where
  toFun w := (ρ w).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)

/-- The contragredient Weyl representation on the split toral Lie algebra. -/
def toralLieRepresentation (K : Type u) [Field K] (P : RootDatum ι X Y) :
    _root_.Representation K P.weylGroup (toralLie K X) where
  toFun w := (lieAction K P w).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

scoped instance normalizedConstants : Algebra K (normalizedCameral a) :=
  Algebra.compHom (normalizedCameral a) (algebraMap K (PowerSeries K))

scoped instance normalizedTower : IsScalarTower K (PowerSeries K) (normalizedCameral a) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := PowerSeries K) (A := normalizedCameral a) rfl

variable [Module.Finite (PowerSeries K) (cameralAlgebra a)]

/-- Functions on the normalization modulo those coming from the cameral cover. -/
abbrev normalizationQuotient :=
  normalizedCameral a ⧸ LinearMap.range (normalizationMap a).toLinearMap

/-- The quotient carries the Weyl action induced from normalized functions. -/
def quotientAction :
    _root_.Representation (PowerSeries K) P.weylGroup (normalizationQuotient a) :=
  cokernelAction (coverRepresentation (cameralAction a))
    (coverRepresentation (normalizedAction a)) (normalizationMap a).toLinearMap
    (fun w z => (normalizedAction_map a w z).symm)

/-- Invariants of the tensor of the normalization quotient with the split Lie algebra. -/
abbrev lieDefect :=
  (diagonal (quotientAction a) (toralLieRepresentation K P)).invariants

set_option maxHeartbeats 800000 in
/-- Map of invariant Lie tensors induced by pullback to the normalization. -/
def liePullback :=
  onFixedTensor (K := K) (coverRepresentation (cameralAction a))
    (coverRepresentation (normalizedAction a)) (normalizationMap a).toLinearMap
    (toralLieRepresentation K P) (fun w z => (normalizedAction_map a w z).symm)

set_option maxHeartbeats 800000 in
/-- Passing to fixed tensors commutes with the normalization quotient. -/
def lieDefectEquiv [Finite P.weylGroup] (hW : IsUnit (Nat.card P.weylGroup : K)) :=
  fixedTensorQuotientEquiv (K := K) (coverRepresentation (cameralAction a))
    (coverRepresentation (normalizedAction a)) (normalizationMap a).toLinearMap
    (fun w z => (normalizedAction_map a w z).symm) (toralLieRepresentation K P)
    (by simpa only [map_natCast] using hW.map (algebraMap K (PowerSeries K)))

/-- The invariant dimension appearing in the local Picard dimension formula. -/
def lieDefectDimension : ℕ := Module.finrank K (lieDefect a)

/-- The invariant normalization defect is finite, with its dimension computed
by the discriminant order and the codimension of the inertia fixed subspace. -/
def LieDefectIndexStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (ι : Type v) [Finite ι]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K), a (rootDiscriminant K P) ≠ 0 →
    ∃ _ : Module.Finite (PowerSeries K) (cameralAlgebra a),
      Module.Finite K (lieDefect a) ∧
      ∀ x, IsCameralLift a x → ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
        2 * lieDefectDimension a + cameralConductor P x h = discriminantOrder a

end Langlands.Ngo.Local
