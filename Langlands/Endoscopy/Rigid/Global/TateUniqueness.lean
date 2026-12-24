import Langlands.Endoscopy.Rigid.Global.TateComparison
import Langlands.Endoscopy.Rigid.Global.TateComponents

/-! # Uniqueness of the simultaneous Tate class

The full idèle version of Tate's construction in Kaletha, *Global rigid inner
forms*, §3.1. Comparison of the orbit components supplies the idèle cochains
for the correction in `TateComparison`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField Galois ClassFieldTheory.Global
open scoped NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "Q" => i.level.Quot

attribute [local instance] relativeIdeleClassAction quotientIdeleAction quotientClassAction
  localIdeleAction

namespace TateCocycle

/-- Comparison of an entry with the Shapiro cocycle of its local component. -/
def adjustEntry (c : i.TateCocycle ι) (q : Q) (w : i.PlacesAbove ι) : J :=
  ((i.tateSection ι w.1.val).adjust c q w.2).val w

theorem adjustEntry_spec (c : i.TateCocycle ι) (q r : Q) (w : i.PlacesAbove ι) :
    (c (q, r)).val w * c.adjustEntry (q * r) w =
      c.adjustEntry q w * (q • c.adjustEntry r (i.shift ι q⁻¹ w)) *
        (i.tateSection ι w.1.val).two (c.localComponent w.1) q r w.2 := by
  let s := i.tateSection ι w.1.val
  have hw : i.shift ι (s.rep w.2)⁻¹ w = i.placeAt ι 1 w.1 := by
    have h : s.rep w.2 • i.liftPlace ι w.1.val = w.2 := by
      change (QuotientGroup.mk (s.rep w.2 * 1) : i.Above ι w.1.val) = w.2
      rw [mul_one, s.proj]
    simp only [shift, placeAt, one_smul, inv_smul_eq_iff.mpr h.symm]
  have h := congrArg (fun x : i.TateValue ι => x.val w) (s.adjust_spec c q r w.2)
  simp only [Subgroup.coe_mul, Pi.mul_apply, TateValue.smul_val, hw] at h
  exact h

private theorem combine {A : Type*} [CommGroup A] {a b c d e f g h j k l m n : A}
    (h₁ : a * b = c * d * e) (h₂ : e * f = g * h * j) (h₃ : k * l = m * n * j) :
    a * (b * f / l) = c * g / m * (d * h / n) * k := by
  rw [← mul_div_assoc, ← mul_assoc, h₁, mul_assoc, h₂, div_mul_div_comm,
    div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_assoc _ k, h₃]
  ac_rfl

variable {c d : i.TateCocycle ι} {b : i.PlacesAbove ι}

/-- Equality of the global and local component classes implies equality in the middle. -/
theorem class_eq_of_components
    (hg : (c.globalComponent b).cohomologyClass = (d.globalComponent b).cohomologyClass)
    (hl : ∀ v, (c.localComponent v).cohomologyClass = (d.localComponent v).cohomologyClass) :
    c.cohomologyClass = d.cohomologyClass := by
  obtain ⟨a, ha⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq hg
  choose t ht using fun v => NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq (hl v)
  let u (q : Q) (w : i.PlacesAbove ι) : J :=
    (i.tateSection ι w.1.val).induced (t w.1) q w.2
  refine TateComparison.class_eq (c := c) (d := d) ⟨fun q => a (i.galEquiv q),
    fun q w => c.adjustEntry q w * u q w / d.adjustEntry q w, ?_, ?_⟩
  · intro q r w
    rw [← c.globalComponent_apply b, ← d.globalComponent_apply b, map_mul]
    exact ha _ _
  · intro q r w
    rw [smul_div', smul_mul']
    exact combine (A := J) (c.adjustEntry_spec q r w)
      ((i.tateSection ι w.1.val).two_congr (c.localComponent w.1) (fun _ _ => rfl)
        (d.localComponent w.1) (t w.1) (ht w.1) q r w.2) (d.adjustEntry_spec q r w)

end TateCocycle

namespace TateComponents

variable (x : i.TateComponents ι)

/-- The simultaneous lift as a class with coefficients in `TateValue`. -/
def tateClass : i.TateH2 ι := x.lift.cohomologyClass

theorem tateClass_eq {c : i.TateCocycle ι} {b : i.PlacesAbove ι}
    (hg : (c.globalComponent b).cohomologyClass = x.global.cohomologyClass)
    (hl : ∀ v, (c.localComponent v).cohomologyClass = (x.atLift v).cohomologyClass) :
    c.cohomologyClass = x.tateClass := by
  apply TateCocycle.class_eq_of_components (b := b) (d := x.lift)
  · rw [x.lift_global, hg]
  · exact fun v => (hl v).trans (x.lift_local v).symm

/-- The rigid finite-level class for the specified pair of compatible classes. -/
def finiteClass (hi : i.Admissible ι) : LevelH2 ι i := x.lift.finiteClass hi

theorem finiteClass_eq (hi : i.Admissible ι) {c : i.TateCocycle ι} {b : i.PlacesAbove ι}
    (hg : (c.globalComponent b).cohomologyClass = x.global.cohomologyClass)
    (hl : ∀ v, (c.localComponent v).cohomologyClass = (x.atLift v).cohomologyClass) :
    c.finiteClass hi = x.finiteClass hi :=
  TateCocycle.finiteClass_congr hi (x.tateClass_eq hg hl)

end TateComponents

end Langlands.Endoscopy.Rigid.Global.Index
