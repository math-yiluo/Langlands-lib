import Langlands.GroupTheory.TwistCoinvariants
import Mathlib.GroupTheory.Index

/-! # Integral twists and Frobenius on the group of components -/

namespace Langlands.Endoscopy.Weighted

open Langlands.GroupTheory

universe u v w
variable {K : Type u} [Group K] {C : Type v} [CommGroup C]

/-- Integral transporters whose Frobenius defect lies in `I`. -/
abbrev IntegralTwist (φ : K ≃* K) (I : Subgroup K) :=
  {y : K // (φ y)⁻¹ * y ∈ I}

/-- Double classes for left multiplication by fixed elements and right
multiplication by `I`. -/
def SameIntegralTwist (φ : K ≃* K) (I : Subgroup K) (y z : IntegralTwist φ I) : Prop :=
  ∃ (g : K) (a : I), φ g = g ∧ z.val = g * y.val * a.val

/-- The image of the defect in the coinvariants of the component group. -/
def integralTwistClass (φ : K ≃* K) {I : Subgroup K} (q : I →* C) (σ : C ≃* C)
    (y : IntegralTwist φ I) : TwistCoinvariants σ :=
  twistClass σ (q ⟨(φ y.val)⁻¹ * y.val, y.property⟩)

/-- Elements of `I` rational after transport by `y`. -/
def twistFixedSubgroup (φ : K ≃* K) (I : Subgroup K) (y : K) : Subgroup I :=
  (φ.toMonoidHom.eqLocus (MonoidHom.id K)).comap
    ((MulAut.conj y).toMonoidHom.comp I.subtype)

/-- The integral points of the connected subgroup are `ker q`. The two
solvability assumptions isolate the uses of Lang's theorem. -/
structure IntegralComponentData (φ : K ≃* K) (I : Subgroup K) (q : I →* C)
    (σ : C ≃* C) : Prop where
  stable : ∀ a : I, φ a.val ∈ I
  equivariant : ∀ a : I, q ⟨φ a.val, stable a⟩ = σ (q a)
  lift : ∀ c : C, ∃ a : I, q a = c ∧ a.val ∈ Subgroup.center K ∧
    ∃ y : K, (φ y)⁻¹ * y = a.val
  lang : ∀ a : I, q a = 1 → (∃ y : K, (φ y)⁻¹ * y = a.val) →
    ∃ b : I, q b = 1 ∧ (φ b.val)⁻¹ * b.val = a.val

/-- Classification of integral twists and comparison with the rational
component index at each twist. -/
def IntegralTwistClassesStatement : Prop :=
  ∀ {K : Type u} [Group K] {C : Type v} [CommGroup C] [Finite C]
    (φ : K ≃* K) (I : Subgroup K) (q : I →* C) (σ : C ≃* C),
    IntegralComponentData φ I q σ →
    (∀ y z : IntegralTwist φ I, integralTwistClass φ q σ y = integralTwistClass φ q σ z ↔
      SameIntegralTwist φ I y z) ∧
    (∀ {Y : Type w} (t : Y → IntegralTwist φ I),
      (∀ y, ∃ i, SameIntegralTwist φ I (t i) y) →
      (∀ i j, SameIntegralTwist φ I (t i) (t j) → i = j) →
      Function.Bijective (fun i => integralTwistClass φ q σ (t i)) ∧
      Finite Y ∧
      ∀ y : IntegralTwist φ I,
        Nat.card Y = q.ker.relIndex (twistFixedSubgroup φ I y.val))

end Langlands.Endoscopy.Weighted
