import Langlands.Stabilization.Geometric.UnipotentFlagTransport
import Langlands.Stabilization.Geometric.OrdinaryLeviWeights

/-! # Weyl orders and the counts of product and flag occurrences -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r s

namespace Langlands.Stabilization.Geometric

/-- Rational coefficients for a pair before multiplying by the Weyl ratios
or by the number of extensions. -/
structure LeviPairOrbit.Scalars (O : LeviPairOrbit.{u}) where
  group : ℚ
  levi : ℚ
  ext : ℚ
  group_eq : (group : ℂ) = O.groupCoefficient
  levi_eq : (levi : ℂ) = O.leviCoefficient
  ext_eq : (ext : ℂ) = O.extensionCoefficient

open Coefficient in
def OrdinaryLeviWeights.scalars {F : Type} [Field F] [NumberField F]
    {O : LeviPairOrbit.{u}} (D : OrdinaryLeviWeights.{u,s} F O)
    (h : OrdinaryLeviWeightsStatement.{u,u,u,u,s}) : O.Scalars :=
  ⟨arthurCoefficient D.A, arthurCoefficient D.B, iLevi D.D D.E,
    (h.1 O D).1, (h.1 O D).2.1, (h.1 O D).2.2⟩

/-- The orders in the numerator and denominator of a Levi multiplicity. -/
def LeviWeylAction.orders (W : LeviWeylAction) : ℕ × ℕ :=
  (Nat.card W.project.ker, Nat.card W.levis.group)

namespace CoefficientCase

attribute [local instance] OrbitalLevis.enumerate

local instance fibreCountsFintype {F : Type u} [Field F] [NumberField F]
    (E : EllipticRepresentatives.{u,v,w,r} F) :
    Fintype E.Index :=
  letI := E.finite
  Fintype.ofFinite _

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

def orderRatio (o : ℕ × ℕ) : ℂ := (o.1 : ℂ) / o.2

namespace StableLevel

variable (R : StableLevel A p S)

def orders : R.Q.Term → ℕ × ℕ
  | .inl _ => (R.W.ambient, R.W.ambient)
  | .inr ⟨i,_⟩ => (R.W.levi i, R.W.ambient)

def endoscopicWeight : R.Q.Term → ℂ
  | .inl x => R.X.full.C.summandWeight x.val
  | .inr ⟨i,x⟩ => (R.X.sub i).C.summandWeight x.val

theorem weight_eq (x : R.Q.Term) : R.Q.weight R.W x = orderRatio (R.orders x) * R.endoscopicWeight x := by
  rcases x with x | ⟨i,x⟩
  · have hp : (R.W.ambient : ℂ) ≠ 0 := by exact_mod_cast R.W.ambient_pos.ne'
    rw [orders, orderRatio, div_self hp, one_mul]
    rfl
  · rfl

theorem distinguished_weight (x : R.Dist) : R.Q.weight R.W x.val = orderRatio (R.orders x.val) := by
  rw [R.weight_eq]
  suffices R.endoscopicWeight x.val = 1 by rw [this, mul_one]
  rcases x with ⟨x | ⟨i,x⟩,h⟩
  · rcases x with ⟨a | j, _⟩
    · cases h
    · rfl
  · rcases x with ⟨a | j, _⟩
    · cases h
    · rfl

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

def flagOrders : H.Flag R K → ℕ × ℕ
  | .inl ⟨e,x⟩ => (K e).orders x.val
  | .inr x => R.orders x.val.val

def groupWeight : H.Flag R K → ℚ
  | .inl ⟨e,_⟩ => (A.C.proper.aux e).weight
  | .inr _ => 1

theorem flagWeight_eq (y : H.Flag R K) :
    H.flagWeight R K y = (H.groupWeight R K y : ℂ) * orderRatio (H.flagOrders R K y) := by
  rcases y with ⟨e,x⟩ | x
  · rw [flagWeight, (K e).distinguished_weight x]
    rfl
  · rw [flagWeight, R.distinguished_weight x.val, groupWeight, Rat.cast_one, one_mul]
    rfl

variable {H R K} (P : FlagOrbits R.Q.Term (H.Flag R K)) (b : P.Orbit) (g : P.Over b)

/-- The two orbit cardinalities use the same multiplicity of transported
labels. The orders and individual coefficients are compared separately. -/
structure FibreCounts where
  pair : LeviPairOrbit.{u}
  inner : LeviWeylAction.{u}
  relative : inner.relative.group ≃* pair.ambient.relative.group
  copies : ℕ
  flags : Nat.card {y // P.flag y = some ⟨b,g⟩} =
    copies * (Nat.card pair.outer.Orbit * Nat.card pair.prime.levis.Orbit)
  products : Nat.card {x // P.orbit x = some b} =
    copies * (Nat.card inner.levis.Orbit * Nat.card pair.ambient.relative.Orbit)
  c : pair.Scalars
  prime : ∀ y, P.flag y = some ⟨b,g⟩ → H.flagOrders R K y = pair.prime.orders
  original : ∀ x, P.orbit x = some b → R.orders x = inner.orders
  group : ∀ y, P.flag y = some ⟨b,g⟩ → H.groupWeight R K y = c.group
  levi : ∀ x, P.orbit x = some b → R.endoscopicWeight x = (c.levi : ℂ)
  extensions : P.iota b g = (Nat.card pair.extensions.Orbit : ℚ) * c.ext

private def byCount {I J : Type*} [Fintype I] (i : I) (he : Nat.card I = Nat.card J) : I ≃ J :=
  let _hi : Nonempty I := ⟨i⟩
  let h : Nat.card I ≠ 0 := Nat.card_pos.ne'
  (Nat.equivFinOfCardPos h).trans ((finCongr he).trans
    (Nat.equivFinOfCardPos (he ▸ h : Nat.card J ≠ 0)).symm)

variable {P b g}

def FibreCounts.labels (C : FibreCounts P b g) :
    P.FibreLabels.{_,_,u} (R.Q.weight R.W) (H.flagWeight R K) b g where
  pair := C.pair
  inner := C.inner
  relative := C.relative
  copies := ULift.{u} (Fin C.copies)
  flags := by
    refine byCount ⟨_,P.flag_lift ⟨b,g⟩⟩ ?_
    rw [C.flags, LeviPairOrbit.Left, Nat.card_prod, Nat.card_prod, Nat.card_ulift, Nat.card_fin]
  products := by
    refine byCount ⟨_,P.orbit_rep b⟩ ?_
    rw [C.products, Nat.card_prod, Nat.card_prod, Nat.card_ulift, Nat.card_fin]
  flagWeight := by
    intro y hy
    rw [H.flagWeight_eq R K, C.group y hy, C.c.group_eq, C.prime y hy]
    rfl
  productWeight := by
    intro x hx
    rw [R.weight_eq, C.levi x hx, C.c.levi_eq, C.original x hx]
    rfl
  extensionWeight := by
    rw [C.extensions, Rat.cast_mul, Rat.cast_natCast, C.c.ext_eq]

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
