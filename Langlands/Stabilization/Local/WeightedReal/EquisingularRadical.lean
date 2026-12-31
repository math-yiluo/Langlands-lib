import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Radical determinants at real equisingular points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The radical action at an equisingular point has trivial fixed subgroup.
The inverse displacement determinant is a continuous twisted class function
and is nonzero at this point. -/
def EquisingularRadicalStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom] (p : rationalPoints M) (C : RealCentralizer τ p) : Prop :=
  Equisingular D C →
    ∃ α : rationalPoints M → (P.U ≅ P.U),
      let d := fun v => (LinearMap.id - Lie.targetMapLinear (α v).inv ℝ).det
      (∀ v, (α v).hom ≫ P.radical ≫ P.incl =
        (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point v)).hom) ∧
      (∀ {S : Over (Spec (CommRingCat.of ℝ))} (x : S ⟶ P.U.X),
        x ≫ (α p).hom.hom.hom = x → x = 1) ∧
      Continuous (fun z : rationalPoints M × rationalPoints P.U =>
        rationalPoints.map (α z.1).inv z.2) ∧
      Continuous (fun v => (Lie.targetMapLinear (α v).hom ℝ).det) ∧
      Continuous d ∧ (∀ x v, d ((rationalTwist τ).conj x v) = d v) ∧ d p ≠ 0

#check EquisingularRadicalStatement

end Langlands.Stabilization.Local.WeightedReal
