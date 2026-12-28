import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Continuous inversion over the closure of a Levi orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Extend the inverse change of variables continuously across the closure
of a regular Levi orbit, at a fixed perturbation. -/
def RealRadicalExtensionStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom] (y : rationalPoints M) (α : P.U ≅ P.U) : Prop :=
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let O := fun x => (rationalTwist τ).conj x y
  α.hom ≫ P.radical ≫ P.incl = (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point y)).hom →
  (LinearMap.id - Lie.targetMapLinear α.inv ℝ).det ≠ 0 →
  ∃ N : rationalPoints M × rationalPoints P.U → rationalPoints P.U, Continuous N ∧
    (∀ v ∈ closure (Set.range O), ∀ u n,
      (rationalTwist θ).conj (i n) (D.point v) = j v * i u * D.z ↔ n = N (v, u)) ∧
    ∀ K : Set (rationalPoints M × rationalPoints P.U), IsCompact K →
      ∃ C : Set (rationalPoints P.U), IsCompact C ∧ ∀ x u n, (O x, u) ∈ K →
        (rationalTwist θ).conj (i n) (D.point (O x)) = j (O x) * i u * D.z → n ∈ C

#check RealRadicalExtensionStatement

end Langlands.Stabilization.Local.WeightedReal
