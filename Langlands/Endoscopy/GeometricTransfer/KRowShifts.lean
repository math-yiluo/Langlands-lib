import Langlands.Endoscopy.GeometricTransfer.KRowClasses

/-! # Character shifts on a family of real matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open Langlands.GroupScheme SimultaneousTransfer KFrame KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}

/-- Regular rows with common representatives. The norm locus of one row identifies
these representatives with the classes over the given geometric orbit. -/
structure OrbitRows (Z : KDiagram C) (R : ∀ e i, (C i).Rows (Z.upper e).E)
    (p : K.points) (m : RegularModel (K.θ p.1) p.2) (hθ : FiniteGeometricOuterOrder (K.θ p.1))
    (a : I → Column K) (δ : J → Z.RegularRow R) where
  base : J
  orbit : Z.OverOrbit R (δ base) p
  injective : Function.Injective a
  reps : ∀ j q, Z.inRow R (δ j) q ↔ q ∈ Set.range a

namespace OrbitRows
variable (B : Z.OrbitRows R p m hθ a δ)
local notation "H" => (KFrame.classSubgroup m hθ)
local notation "D" => (KFrame.classSubgroup m hθ →* ℂˣ)
local notation "Δ" => fun j i => Z.rowFactor R (δ j) (a i)

/-- The group labels use the actual representatives at the base row. -/
def coord : I ≃ H := B.orbit.enumerate m hθ a B.injective (B.reps B.base)

include B in
theorem nonzero (j : J) (i : I) : (Δ) j i ≠ 0 := by
  have hm := (B.reps j (a i)).mpr ⟨i, rfl⟩
  exact Component.factorAt_ne_zero (Z.upper (δ j).1) (C (a i).1)
    (R (δ j).1 (a i).1) ⟨(δ j).2.val, (δ j).2.property (a i).1⟩ hm

/-- A character changes the column dependence of a row up to one common scalar. -/
def Shift (χ : D) (j k : J) : Prop :=
  ∃ c : ℂˣ, ∀ i, (Δ) k i = (c : ℂ) * (χ (B.coord i) : ℂ) * (Δ) j i

/-- A shift is available from each row within the family. -/
def Allows (χ : D) : Prop := ∀ j, ∃ k, B.Shift χ j k

/-- Availability only has to distinguish nonidentity classes from one. -/
def Separates : Prop := ∀ x : H, x ≠ 1 → ∃ χ : D, B.Allows χ ∧ χ x ≠ 1

variable {B} {j k l : J}

private theorem mul_factors {A : Type*} [CommGroup A] (χ ψ : A →* ℂˣ) (x : A)
    (c d : ℂˣ) (u : ℂ) :
    (c : ℂ) * (χ x : ℂ) * ((d : ℂ) * (ψ x : ℂ) * u) =
      ((c * d : ℂˣ) : ℂ) * ((χ * ψ) x : ℂ) * u := by
  rw [MonoidHom.mul_apply, Units.val_mul, Units.val_mul]
  ac_rfl

theorem Shift.mul {χ ψ : D} (h : B.Shift χ k l) (g : B.Shift ψ j k) : B.Shift (χ * ψ) j l := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := g
  refine ⟨c * d, fun i => ?_⟩
  rw [hc, hd]
  exact mul_factors χ ψ (B.coord i) c d ((Δ) j i)

theorem Shift.unique {χ ψ : D} (h : B.Shift χ j k) (g : B.Shift ψ j k) : χ = ψ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := g
  have e (x : H) : c * χ x = d * ψ x := by
    obtain ⟨i, rfl⟩ := B.coord.surjective x
    exact Units.ext (mul_right_cancel₀ (B.nonzero j i) ((hc i).symm.trans (hd i)))
  have he : c = d := by simpa using e 1
  subst d
  exact MonoidHom.ext fun x => mul_left_cancel (e x)

private theorem ratio_factors {A : Type*} [CommGroup A] (χ : A →* ℂˣ) (x y : A)
    (c : ℂˣ) (u v : ℂ) :
    ((c : ℂ) * (χ x : ℂ) * u)⁻¹ * ((c : ℂ) * (χ y : ℂ) * v) =
      (χ (y / x) : ℂ) * (u⁻¹ * v) := by
  rw [map_div, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, mul_inv]
  calc
    _ = ((c : ℂ)⁻¹ * c) * ((χ y : ℂ) * (χ x : ℂ)⁻¹ * (u⁻¹ * v)) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ c.ne_zero, one_mul]

theorem Shift.ratio {χ : D} (h : B.Shift χ j k) (i r : I) :
    ((Δ) k i)⁻¹ * (Δ) k r = (χ (B.coord r / B.coord i) : ℂ) * (((Δ) j i)⁻¹ * (Δ) j r) := by
  obtain ⟨c, hc⟩ := h
  rw [hc, hc]
  exact ratio_factors χ (B.coord i) (B.coord r) c ((Δ) j i) ((Δ) j r)

variable (B)

private def shiftMonoid : Submonoid D where
  carrier := {χ | B.Allows χ}
  one_mem' := fun j => ⟨j, 1, by simp⟩
  mul_mem' := by
    intro χ ψ h g j
    obtain ⟨k, hk⟩ := g j
    obtain ⟨l, hl⟩ := h k
    exact ⟨l, Shift.mul (B := B) (χ := χ) (ψ := ψ) (k := k) hl hk⟩

/-- The available shifts are closed under inversion by finiteness of the dual group. -/
def shifts : Subgroup D where
  __ := B.shiftMonoid
  inv_mem' := by
    intro χ h
    have := finite_classSubgroup m hθ
    have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ
    have : Finite D := Finite.of_injective e e.injective
    have he : χ⁻¹ = χ ^ (orderOf χ - 1) := by
      refine inv_eq_of_mul_eq_one_left (b := χ) (a := χ ^ (orderOf χ - 1)) ?_
      exact (pow_succ χ (orderOf χ - 1)).symm.trans (by
        rw [Nat.sub_add_cancel (orderOf_pos χ), pow_orderOf_eq_one])
    rw [he]
    exact B.shiftMonoid.pow_mem h _

variable {B}

/-- The annihilator of the subgroup of shifts is trivial, so all characters occur. -/
theorem Separates.allows (h : B.Separates) (χ : D) : B.Allows χ := by
  have := finite_classSubgroup m hθ
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom H ℂ
  have hi : (e (e.symm (OrderDual.toDual B.shifts))).ofDual = B.shifts := by
    rw [OrderIso.apply_symm_apply]; rfl
  change χ ∈ B.shifts
  rw [← hi, CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
  intro x hx
  by_cases hx' : x = 1
  · rw [hx', map_one]
  obtain ⟨ψ, hψ, hn⟩ := h x hx'
  exact (hn ((CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ B.shifts x).mp hx ψ hψ)).elim

/-- Select a row for each character, with no repetitions. -/
theorem Separates.select (h : B.Separates) :
    ∃ s : D ↪ J, ∀ χ, B.Shift χ B.base (s χ) := by
  choose s hs using fun χ => h.allows χ B.base
  refine ⟨⟨s, ?_⟩, hs⟩
  intro χ ψ he
  exact (hs χ).unique (he.symm ▸ hs ψ : B.Shift ψ B.base (s χ))

end OrbitRows
end Langlands.Endoscopy.GeometricTransfer.KDiagram
