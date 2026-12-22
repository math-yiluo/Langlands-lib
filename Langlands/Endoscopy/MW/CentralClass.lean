import Langlands.Endoscopy.DualCentreProof
import Langlands.Endoscopy.Data.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Continuous Weil classes in the center of the dual group -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Generic Parameter

variable (D : BasedDatum.{0,0,0})

/-- Action on the full coroot annihilator, including its finite part. -/
def centreAction : D.datum.Aut →* MulAut (dualCentre D) where
  toFun a :=
    { toFun z := ⟨dualAction D a z.val, (dualAction_mem_dualCentre_iff D a _).mpr z.property⟩
      invFun z := ⟨dualAction D a⁻¹ z.val, (dualAction_mem_dualCentre_iff D a⁻¹ _).mpr z.property⟩
      left_inv z := Subtype.ext (by change dualAction D a⁻¹ (dualAction D a z.val) = z.val
                                    rw [map_inv]; exact MulEquiv.symm_apply_apply _ _)
      right_inv z := Subtype.ext (by change dualAction D a (dualAction D a⁻¹ z.val) = z.val
                                     rw [map_inv]; exact MulEquiv.apply_symm_apply _ _)
      map_mul' z t := Subtype.ext (map_mul (dualAction D a) z.val t.val) }
  map_one' := MulEquiv.ext fun z => Subtype.ext (by change dualAction D 1 z.val = z.val
                                                    rw [map_one]; rfl)
  map_mul' a b := MulEquiv.ext fun z => Subtype.ext (by
    change dualAction D (a * b) z.val = dualAction D a (dualAction D b z.val)
    rw [map_mul]; rfl)

variable {W : Type} [Group W] (s : W →* MulAut (dualCentre D))

/-- The coboundary in the convention of `Data.Cohomologous`. -/
def coboundary : dualCentre D →* (W → dualCentre D) where
  toFun z w := z * s w z⁻¹
  map_one' := by ext w : 1; simp
  map_mul' z t := by ext w : 1; simp only [Pi.mul_apply, mul_inv_rev, map_mul]; ac_rfl

variable [TopologicalSpace W]

/-- Analytic continuity in every character coordinate. -/
def CentreContinuous (a : W → dualCentre D) : Prop :=
  ∀ y, Continuous (fun w => (a w).val y)

/-- Continuous crossed homomorphisms. -/
def centralCocycles : Subgroup (W → dualCentre D) where
  carrier a := CentreContinuous D a ∧ ∀ v w, a (v * w) = a v * s v (a w)
  one_mem' := ⟨fun _ => continuous_const, by simp⟩
  mul_mem' {a b} ha hb := ⟨fun y => (ha.1 y).mul (hb.1 y), by
    intro v w
    simp only [Pi.mul_apply, ha.2, hb.2, map_mul]
    ac_rfl⟩
  inv_mem' {a} ha := ⟨fun y => (ha.1 y).inv, by
    intro v w
    simp only [Pi.inv_apply, ha.2, mul_inv_rev, map_inv, mul_comm]⟩

/-- Coboundaries among continuous cocycles. -/
def centralBoundaries : Subgroup (centralCocycles D s) :=
  (coboundary D s).range.comap (centralCocycles D s).subtype

/-- Continuous first cohomology for the central action. -/
abbrev CentralH1 := centralCocycles D s ⧸ centralBoundaries D s

/-- The class of a central cocycle. -/
def centralClass : centralCocycles D s →* CentralH1 D s := QuotientGroup.mk' _

/-- Coordinates identifying the two centers as topological groups with Weil action.
The action in the matrix group can be computed with any lift of a Weil element. -/
structure CentreCoordinates (L : MatrixLGroup W) where
  equiv : dualCentre D ≃* Data.center L
  onto : ∀ w : W, ∃ g, (g, w) ∈ L.group
  topology : ∀ a : W → dualCentre D, CentreContinuous D a ↔ Continuous (fun w => (equiv (a w)).val)
  action : ∀ x ∈ L.group, ∀ z, (equiv (s x.2 z)).val = x.1 * (equiv z).val * x.1⁻¹

/-- Continuous first cohomology in lattice and matrix coordinates. -/
def CentralClassStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) {W : Type} [Group W] [TopologicalSpace W]
    (s : W →* MulAut (dualCentre D)),
    Function.Surjective (centralClass D s) ∧
    (∀ a b : centralCocycles D s, centralClass D s a = centralClass D s b ↔
      ∃ z : dualCentre D, ∀ w, b.val w = a.val w * (z * s w z⁻¹)) ∧
    ∀ (L : MatrixLGroup W) (C : CentreCoordinates D s L),
      (∀ f : W → ComplexGL L.n, Data.IsCocycle L f ↔
        ∃! a : centralCocycles D s, ∀ w, (C.equiv (a.val w)).val = f w) ∧
      ∀ a b : centralCocycles D s, centralClass D s a = centralClass D s b ↔
        Data.Cohomologous L (fun w => (C.equiv (a.val w)).val) (fun w => (C.equiv (b.val w)).val)

end Langlands.Endoscopy.MW
