import Langlands.Endoscopy.Weighted.FacetRestriction
import Langlands.GroupScheme.Lie.SemisimpleCentralizerSmooth

/-! # The rational centralizer in a toral chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

/-- The full rational centralizer has the root subsystem cut out by the lift.
The last conclusion identifies the stabilizer of a regular toral sum. -/
def LeadingSubsystemStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Facet.Chart R P} (f : C.Coordinates),
    IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : SeparableClosure F) →
    S ⊆ R → ∀ (z : RationalLie.Space C.G) (Z₀ : ToralPoint D B.tameField),
    f.coords z = (Z₀, 0) → (∀ i ∈ R, Z₀ (D.datum.root i) = 0 ↔ i ∈ S) →
    ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] (j : H ⟶ C.G),
    IsClosedSubgroup j → (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j →
    C.Subsystem S j ∧
    (∀ y : RationalLie.Space C.G, (∀ a : R, a.val ∉ S → (f.coords y).2 a = 0) ↔
      ∃! b : RationalLie.Space H, Lie.targetMapLinear j F b = y) ∧
    ∀ (b : RationalLie.Space H) (X₀ : ToralPoint D B.tameField),
      f.coords (Lie.targetMapLinear j F b) = (X₀, 0) →
      (∀ i ∈ R, (Z₀ + X₀) (D.datum.root i) ≠ 0) →
      stabilizer (rationalPoints C.G) (z + Lie.targetMapLinear j F b) =
        (stabilizer (rationalPoints H) b).map (rationalPoints.map j)

end Langlands.Endoscopy.Weighted
