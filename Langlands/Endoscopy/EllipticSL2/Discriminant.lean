import Langlands.Endoscopy.EllipticSL2.Models
import Langlands.GroupScheme.SpecialLinearWeilRootGroups

/-! # The moving determinant and the elliptic transfer discriminant in SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

open GroupScheme SimultaneousTransfer

universe u

local instance (F : Type u) [Field F] : IsAffineHom (group F).X.hom :=
  SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of F)

local instance (F : Type u) [Field F] : LocallyOfFiniteType (group F).X.hom :=
  SpecialLinear.locallyOfFiniteType_groupScheme (Fin 2) (CommRingCat.of F)

/-- Signed determinant before applying an absolute value. -/
def signedDiscriminant {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : rationalPoints G) : F :=
  movingDet (adjointDifferential (Iso.refl G) p)

/-- The nonnegative root factor in trace coordinates, with the absolute value
of the ground field normalized by its residue cardinality. -/
def deltaIV {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (δ : SL(2, F)) : ℂ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (δ.val.trace ^ 2 - 4))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The signed determinant on the actual moving quotient and its absolute
square root on the whole regular elliptic trace fibre. -/
def DiscriminantStatement : Prop :=
  (∀ (F : Type u) [Field F] [CharZero F] (δ : SL(2, F)), δ.val.trace ^ 2 ≠ 4 →
    signedDiscriminant ((rationalMatrix F).symm δ) =
      4 - δ.val.trace ^ 2) ∧
  (∀ (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    ∀ δ : SL(2, F), δ.val.trace = (embed d z).val.trace →
      let v := LocalField.residueNormalizedAbsoluteValue F
      δ.val.trace ^ 2 - 4 = 4 * d * z.val.val.im ^ 2 ∧
      sqrtDiscriminant (Iso.refl (group F)) ((rationalMatrix F).symm δ) = deltaIV δ ∧
      deltaIV δ = ((v (2 * z.val.val.im) * Real.sqrt (v d) : ℝ) : ℂ) ∧ deltaIV δ ≠ 0)

end Langlands.Endoscopy.EllipticSL2
