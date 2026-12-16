import Langlands.Endoscopy.Nonstandard.PairedRootData

/-! # Duality of based root data and their automorphisms -/

noncomputable section

namespace Langlands.Endoscopy

open Nonstandard

/-- Exchange the two lattices and use the base of simple coroots. -/
def dualDatum (D : BasedDatum) : BasedDatum where
  I := D.I
  X := D.Y
  Y := D.X
  datum := D.datum.flip
  base := D.base.flip

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)

/-- Automorphisms of the full datum preserving the base. -/
def basedAutomorphisms (b : P.Base) : Subgroup P.Aut where
  carrier a := ∀ i, i ∈ b.support ↔ a.indexEquiv i ∈ b.support
  one_mem' _ := Iff.rfl
  mul_mem' ha hb i := (hb i).trans (ha _)
  inv_mem' {a} ha i := by
    change i ∈ b.support ↔ a.indexEquiv.symm i ∈ b.support
    simpa only [Equiv.apply_symm_apply] using (ha (a.indexEquiv.symm i)).symm

/-- Interchanging the two maps reverses composition. -/
private def swapMaps (a : P.Aut) : P.flip.Aut where
  weightMap := a.coweightMap
  coweightMap := a.weightMap
  indexEquiv := a.indexEquiv.symm
  weight_coweight_transpose := by
    ext x y
    exact (a.toLinearMap_weightEquiv x y).symm
  root_weightMap := a.coroot_coweightMap
  coroot_coweightMap := a.root_weightMap
  bijective_weightMap := a.bijective_coweightMap
  bijective_coweightMap := a.bijective_weightMap

/-- Duality sends a left action to a left action by inverse transpose. -/
def flipAut : P.Aut ≃* P.flip.Aut where
  toFun a := swapMaps P a⁻¹
  invFun a := (swapMaps P.flip a)⁻¹
  left_inv a := inv_inv a
  right_inv a := congrArg (swapMaps P) (inv_inv (swapMaps P.flip a : P.Aut))
  map_mul' a b := by rw [mul_inv_rev]; rfl

@[simp] theorem flipAut_indexEquiv (a : P.Aut) : (flipAut P a).indexEquiv = a.indexEquiv := rfl

theorem flipAut_weight (a : P.Aut) (y : Y) :
    (flipAut P a).weightEquiv y = a.coweightEquiv.symm y := rfl

theorem flipAut_coweight (a : P.Aut) (x : X) :
    (flipAut P a).coweightEquiv x = a.weightEquiv.symm x := rfl

/-- The outer groups on the two sides of duality have the same simple indices. -/
def flipBased (b : P.Base) : basedAutomorphisms P b ≃* basedAutomorphisms P.flip b.flip where
  toFun a := ⟨flipAut P a, a.property⟩
  invFun a := ⟨(flipAut P).symm a, a.property⟩
  left_inv a := Subtype.ext ((flipAut P).left_inv a)
  right_inv a := Subtype.ext ((flipAut P).right_inv a)
  map_mul' a b := Subtype.ext (map_mul (flipAut P) a.val b.val)

/-- Duality on Weyl groups, including the inverse-transpose action on the full
cocharacter lattice and compatibility with conjugation by based automorphisms. -/
def DualWeylStatement : Prop :=
  ∀ (I X Y : Type*) [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y) (b : P.Base),
    (∀ i, flipAut P (RootPairing.Equiv.reflection P i) = RootPairing.Equiv.reflection P.flip i) ∧
    (∀ a : P.Aut, a ∈ P.weylGroup ↔ flipAut P a ∈ P.flip.weylGroup) ∧
    ∃ e : P.weylGroup ≃* P.flip.weylGroup,
      (∀ w, (e w).val = flipAut P w.val) ∧
      (∀ w y, (e w).val.weightEquiv y = w.val.coweightEquiv.symm y) ∧
      ∀ (a : basedAutomorphisms P b) (w : P.weylGroup),
        ∃ v : P.weylGroup, v.val = a.val * w.val * a.val⁻¹ ∧
          (e v).val = (flipBased P b a).val * (e w).val * (flipBased P b a).val⁻¹

end Langlands.Endoscopy
