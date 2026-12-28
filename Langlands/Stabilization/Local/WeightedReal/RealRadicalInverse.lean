import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Inverse substitution on a real twisted radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The inverse radical substitution, chosen jointly measurably on a twisted
Levi orbit and extended by one away from that orbit. -/
def RealRadicalInverseStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom] (y : rationalPoints M)
    (du : Measure (rationalPoints P.U)) [du.IsHaarMeasure] : Prop :=
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let O := fun x => (rationalTwist τ).conj x y
  let b := (Lie.targetMapLinear P.action.hom ℝ).det
  ∀ α : P.U ≅ P.U,
    α.hom ≫ P.radical ≫ P.incl = (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point y)).hom →
    let d := (LinearMap.id - Lie.targetMapLinear α.inv ℝ).det
    let c := Real.toNNReal |d⁻¹| * Real.toNNReal |b⁻¹|
    d ≠ 0 → 0 < c ∧
    ∃ N : rationalPoints M × rationalPoints P.U → rationalPoints P.U,
      Measurable N ∧ (∀ v ∉ Set.range O, ∀ u, N (v, u) = 1) ∧ ∀ x,
        let V := fun u => N (O x, u)
        Function.Bijective V ∧ du = c • du.map V ∧
        ∀ u, (rationalTwist θ).conj (i (V u)) (D.point (O x)) = j (O x) * i u * D.z

#check RealRadicalInverseStatement

end Langlands.Stabilization.Local.WeightedReal
