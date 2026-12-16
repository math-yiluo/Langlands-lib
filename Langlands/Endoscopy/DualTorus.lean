import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # Complex points of a dual torus and the coroot annihilator -/

noncomputable section

namespace Langlands.Endoscopy

open Nonstandard Multiplicative

universe u v w

variable (D : BasedDatum)

/-- Complex points of the torus whose character lattice is the cocharacter lattice of `D`. -/
abbrev DualTorus := Multiplicative D.Y →* ℂˣ

/-- Left action on complex points, by precomposition with the inverse of the
left action on the cocharacter lattice. -/
def dualAction : D.datum.Aut →* MulAut (DualTorus D) where
  toFun a :=
    { toFun := fun κ => κ.comp a.coweightMap.toAddMonoidHom.toMultiplicative
      invFun := fun κ => κ.comp a.coweightEquiv.symm.toAddMonoidHom.toMultiplicative
      left_inv := by
        intro κ
        apply MonoidHom.ext
        intro y
        change κ (ofAdd (a.coweightEquiv (a.coweightEquiv.symm y.toAdd))) = κ y
        rw [LinearEquiv.apply_symm_apply]
        rfl
      right_inv := by
        intro κ
        apply MonoidHom.ext
        intro y
        change κ (ofAdd (a.coweightEquiv.symm (a.coweightEquiv y.toAdd))) = κ y
        rw [LinearEquiv.symm_apply_apply]
        rfl
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext (fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext (fun _ => rfl)

theorem dualAction_apply (a : D.datum.Aut) (κ : DualTorus D) (y : D.Y) :
    dualAction D a κ (ofAdd y) = κ (ofAdd (a.coweightEquiv y)) := rfl

/-- The subgroup annihilating all coroots. -/
def dualCentre : Subgroup (DualTorus D) where
  carrier κ := ∀ i, κ (ofAdd (D.datum.coroot i)) = 1
  one_mem' _ := rfl
  mul_mem' h k i := by rw [MonoidHom.mul_apply, h i, k i, one_mul]
  inv_mem' h i := by rw [MonoidHom.inv_apply, h i, inv_one]

theorem mem_dualCentre (κ : DualTorus D) :
    κ ∈ dualCentre D ↔ ∀ i, κ (ofAdd (D.datum.coroot i)) = 1 := Iff.rfl

/-- The full character module of the dual centre, with torsion retained. -/
abbrev DualCentreLattice := D.Y ⧸ D.datum.corootSpan ℤ

/-- Pull a character back along the integral quotient map. -/
def dualCentrePull : (Multiplicative (DualCentreLattice D) →* ℂˣ) →* dualCentre D where
  toFun χ := ⟨χ.comp (D.datum.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative, fun i => by
    change χ (ofAdd ((D.datum.corootSpan ℤ).mkQ (D.datum.coroot i))) = 1
    have h : (D.datum.corootSpan ℤ).mkQ (D.datum.coroot i) = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr (D.datum.corootSpanMem ℤ i).property
    rw [h, ofAdd_zero, map_one]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Topology of pointwise evaluation, applicable also to nonfree character modules. -/
abbrev evaluationTopology (M : Type*) [AddCommGroup M] : TopologicalSpace (Multiplicative M →* ℂˣ) :=
  TopologicalSpace.induced (fun χ y => χ (ofAdd y)) inferInstance

/-- The integral quotient describes the entire coroot annihilator with its evaluation
 topology. The Weyl action is trivial there, and every datum automorphism acts by
 pullback on the quotient characters. -/
def DualCentreStatement : Prop :=
  ∀ D : BasedDatum.{u,v,w},
    Function.Bijective (dualCentrePull D) ∧
    evaluationTopology (DualCentreLattice D) =
      TopologicalSpace.induced (fun χ => (dualCentrePull D χ).val) (evaluationTopology D.Y) ∧
    (∀ (w : D.datum.weylGroup) (κ : dualCentre D), dualAction D w.val κ.val = κ.val) ∧
    (∀ a : D.datum.Aut, ∀ κ, dualAction D a κ ∈ dualCentre D ↔ κ ∈ dualCentre D) ∧
    ∃ ρ : D.datum.Aut →* (DualCentreLattice D ≃ₗ[ℤ] DualCentreLattice D),
      (∀ a y, ρ a ((D.datum.corootSpan ℤ).mkQ y) =
        (D.datum.corootSpan ℤ).mkQ (a.coweightEquiv.symm y)) ∧
      ∀ a χ, dualAction D a (dualCentrePull D χ).val =
        (dualCentrePull D (χ.comp (ρ a).symm.toAddMonoidHom.toMultiplicative)).val

end Langlands.Endoscopy
