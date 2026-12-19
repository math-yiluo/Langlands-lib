import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Analysis.Complex.Basic

/-! # The sign at a ramified norm-one torus -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization

/-- A field involution with a specified nonzero anti-invariant element. -/
structure Plane (E : Type*) [Field E] where
  σ : E ≃+* E
  invol : Function.Involutive σ
  axis : Eˣ
  neg : σ axis = -(axis : E)

namespace Plane

variable {E : Type*} [Field E] (A : Plane E)

def conj : Eˣ →* Eˣ := Units.map A.σ.toMonoidHom

@[simp] theorem conj_val (y : Eˣ) : (A.conj y : E) = A.σ y := rfl

@[simp] theorem conj_conj (y : Eˣ) : A.conj (A.conj y) = y :=
  Units.ext (A.invol y)

def torus : Subgroup Eˣ := (MonoidHom.id Eˣ * A.conj).ker

theorem mem_torus (z : Eˣ) : z ∈ A.torus ↔ z * A.conj z = 1 := Iff.rfl

/-- The quotient map in the norm-one coordinate. -/
def ratio : Eˣ →* A.torus where
  toFun y := ⟨y / A.conj y, by
    rw [A.mem_torus, map_div, A.conj_conj, div_mul_div_cancel, div_self']⟩
  map_one' := Subtype.ext (by simp)
  map_mul' y z := Subtype.ext (by simp [div_mul_div_comm])

theorem ratio_one_iff (y : Eˣ) : A.ratio y = 1 ↔ A.conj y = y := by
  change (⟨y / A.conj y, _⟩ : A.torus) = 1 ↔ _
  rw [Subtype.ext_iff]
  change y / A.conj y = 1 ↔ _
  rw [div_eq_one, eq_comm]

@[simp] theorem ratio_axis : (A.ratio A.axis).val = -1 := by
  change A.axis / A.conj A.axis = -1
  rw [div_eq_iff_eq_mul]
  apply Units.ext
  simp [A.neg]

/-- Off `-1`, use the lift `1 + z`. Over `-1`, use the anti-invariant axis. -/
def lift (z : A.torus) : Eˣ :=
  if h : 1 + (z.val : E) = 0 then A.axis else Units.mk0 _ h

@[simp] theorem ratio_lift (z : A.torus) : A.ratio (A.lift z) = z := by
  unfold lift
  split_ifs with h
  · apply Subtype.ext
    rw [A.ratio_axis]
    apply Units.ext
    exact (eq_neg_of_add_eq_zero_right h).symm
  · apply Subtype.ext
    change Units.mk0 _ h / A.conj (Units.mk0 _ h) = z.val
    rw [div_eq_iff_eq_mul]
    apply Units.ext
    have hz : (z.val : E) * A.σ z.val = 1 := congrArg Units.val ((A.mem_torus _).mp z.property)
    simp only [Units.val_mk0, Units.val_mul, conj_val, map_add, map_one, mul_add, mul_one, hz, add_comm]

variable [TopologicalSpace E] [IsTopologicalRing E] [ContinuousInv₀ E] [T1Space E] [NeZero (2 : E)]

theorem continuousAt_lift : ContinuousAt A.lift 1 := by
  rw [Units.isEmbedding_val₀.continuousAt_iff]
  have hc : Continuous fun z : A.torus => 1 + (z.val : E) :=
    continuous_const.add (Units.continuous_val.comp continuous_subtype_val)
  have h1 : 1 + (((1 : A.torus).val) : E) ≠ 0 := by simpa [one_add_one_eq_two] using (two_ne_zero : (2 : E) ≠ 0)
  apply (hc.continuousAt (x := 1)).congr
  filter_upwards [hc.continuousAt.eventually_ne h1] with z hz
  simp [lift, hz]

variable (ψ : Eˣ →ₜ* ℂˣ) (hψ : ∀ y, A.conj y = y → ψ y = 1)

omit [IsTopologicalRing E] [ContinuousInv₀ E] [T1Space E] [NeZero (2 : E)] in
include hψ in
theorem lift_eval (y : Eˣ) : ψ (A.lift (A.ratio y)) = ψ y := by
  rw [← div_eq_one, ← map_div]
  apply hψ
  rw [← A.ratio_one_iff, map_div, ratio_lift, div_self']

/-- Descent of a character trivial on the fixed field. -/
def descend (hψ : ∀ y, A.conj y = y → ψ y = 1) : A.torus →ₜ* ℂˣ :=
  let f : A.torus →* ℂˣ := {
    toFun := fun z => ψ (A.lift z)
    map_one' := by simpa using A.lift_eval ψ hψ 1
    map_mul' := by
      intro z w
      simpa using A.lift_eval ψ hψ (A.lift z * A.lift w) }
  { f with
    continuous_toFun := continuous_of_continuousAt_one f <|
      ψ.continuous.continuousAt.comp A.continuousAt_lift }

@[simp] theorem descend_ratio (y : Eˣ) : A.descend ψ hψ (A.ratio y) = ψ y :=
  A.lift_eval ψ hψ y

theorem unique (χ : A.torus →ₜ* ℂˣ) (h : ∀ y, χ (A.ratio y) = ψ y) :
    χ = A.descend ψ hψ := by
  ext z : 1
  rw [← A.ratio_lift z, descend_ratio, h]

variable (F : Type*) [Field F] [TopologicalSpace F]

/-- The multiplicative data of the quadratic norm relative to the given involution. -/
structure Norm where
  incl : Fˣ →* Eˣ
  injective : Function.Injective incl
  fixed : ∀ y, A.conj y = y ↔ ∃ x, incl x = y
  map : Eˣ →ₜ* Fˣ
  product : ∀ y, incl (map y) = y * A.conj y

variable {A F} (N : A.Norm F)

namespace Norm

omit [IsTopologicalRing E] [ContinuousInv₀ E] [T1Space E] [NeZero (2 : E)] in
theorem map_incl (x : Fˣ) : N.map (N.incl x) = x ^ 2 := by
  apply N.injective
  rw [N.product, (N.fixed _).mpr ⟨x, rfl⟩, map_pow, sq]

variable (χ : Fˣ →ₜ* ℂˣ) (hχ : ∀ x, χ x ^ 2 = 1)

/-- Pull a quadratic character back by the norm and descend through the ratio map. -/
def twist (hχ : ∀ x, χ x ^ 2 = 1) : A.torus →ₜ* ℂˣ :=
  A.descend (χ.comp N.map) (by
    intro y hy
    obtain ⟨x, rfl⟩ := (N.fixed y).mp hy
    change χ (N.map (N.incl x)) = 1
    rw [N.map_incl, map_pow, hχ])

@[simp] theorem twist_ratio (y : Eˣ) : N.twist χ hχ (A.ratio y) = χ (N.map y) :=
  A.descend_ratio _ _ y

theorem twist_square (z : A.torus) : N.twist χ hχ z ^ 2 = 1 := by
  rw [← A.ratio_lift z, twist_ratio, hχ]

theorem twist_minus_one (z : A.torus) (hz : z.val = -1) :
    N.twist χ hχ z = χ (N.map A.axis) := by
  rw [show z = A.ratio A.axis from Subtype.ext (hz.trans A.ratio_axis.symm), twist_ratio]

end Norm

end Plane
end Langlands.Endoscopy.Real.ProductGlobalization
