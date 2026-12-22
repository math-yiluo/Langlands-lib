import Langlands.Stabilization.Geometric.LeviRearrangement
import Langlands.Stabilization.Geometric.SL2GeometricFactor
import Mathlib.Algebra.Group.PUnit

/-! # The identity pair for the split diagonal torus of SL₂ -/

noncomputable section

universe u

namespace Langlands.Stabilization.Geometric

/-- The rational Weyl group of the split diagonal torus. -/
abbrev sl2DiagonalWeyl (F : Type u) [Field F] :=
  ↥(Subgroup.normalizer (sl2Diagonal F)) ⧸
    (sl2Diagonal F).subgroupOf (Subgroup.normalizer (sl2Diagonal F))

namespace SplitIdentity

variable (W : Type u) [Group W] [Finite W]

/-- The action on one fixed label, retaining the whole acting group. -/
def singleton : MarkedAction.{u} where
  group := W
  space := PUnit.{u+1}
  action := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  point := PUnit.unit

/-- The stabilizer of a fixed label is the whole group. -/
def stabilizer : (singleton W).stab ≃* W where
  toFun g := g.val
  invFun g := ⟨g, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The minimum is the split torus, so its internal Weyl group is trivial. -/
def weyl : LeviWeylAction.{u} where
  levis := singleton W
  relative := singleton W
  project := (stabilizer W).toMonoidHom
  onto := (stabilizer W).surjective

/-- The identity Levi datum inside the identity ambient datum. Both outer
groups for the individual identity data are trivial. The outer action
on the marked extensions still uses the relative Weyl group. -/
def pair : LeviPairOrbit.{u} where
  prime := weyl W
  outer := singleton PUnit.{u+1}
  ambient := weyl W
  extensions := singleton W
  restrict := (stabilizer W).symm.toMonoidHom
  restrict_onto := (stabilizer W).symm.surjective
  forget := 1
  forget_onto := fun _ => ⟨1, Subtype.ext (Subsingleton.elim (α := PUnit.{u+1}) _ _)⟩
  inner := {
    toFun := fun g => g.val.val
    invFun := fun g => ⟨⟨g, rfl⟩, rfl⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  centerG := 1
  centerR := 1
  centerG_pos := Nat.one_pos
  centerR_pos := Nat.one_pos
  kernelRatio := 1

end SplitIdentity

/-- The orbit count and identity summand with trivial central data. `z`
can be the value of the entire torus term at a test. Removing the ambient
identity contribution leaves zero in this orbit. -/
def SL2IdentityOrbitStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F],
    Nat.card (sl2DiagonalWeyl F) = 2 ∧
    ∃ _inst : Finite (sl2DiagonalWeyl F),
      let X := SplitIdentity.pair (sl2DiagonalWeyl F)
      Nat.card X.Left = 1 ∧ Nat.card X.Right = 1 ∧
      Nat.card X.ambient.project.ker = 1 ∧ X.ambient.ratio = 1 / 2 ∧
      X.groupCoefficient = 1 ∧ X.leviCoefficient = 1 ∧ X.extensionCoefficient = 1 ∧
      X.leftWeight = 1 / 2 ∧ X.rightWeight = 1 / 2 ∧
      ∀ z : ℂ, (∑ᶠ _ : X.Left, X.leftWeight * z) = (1 / 2) * z ∧
        (∑ᶠ _ : X.Right, X.rightWeight * z) - X.ambient.ratio * z = 0

end Langlands.Stabilization.Geometric
