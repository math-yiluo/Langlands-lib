import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # Compact bounds modulo the Levi for regular perturbations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean
  NNReal RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Compact bounds on the left Levi cosets of conjugators for each sufficiently
small regular perturbation of the Levi point. -/
def RegularConjugatorStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M)
    (S : ↥(parabolics R a)) [IsAffineHom (X.A.par S).U.X.hom] [IsAffine (X.A.par S).U.X.left]
    [LocallyOfFiniteType (X.A.par S).U.X.hom] : Prop :=
  let P := X.A.par S
  let T := (restrictedRoots a R).erase 0
  let j := rationalPoints.map D.j
  let I := Lie.targetMapLinear (P.radical ≫ P.incl) ℝ
  let F := fun H => Lie.targetMapLinear (G.innerIso (j (X.exp H))).hom ℝ
  let W := fun β : T => ⨅ H, LinearMap.ker ((F H) ∘ₗ I - Real.exp ⟪β.val, H⟫ • I)
  (⨆ β, W β) = ⊤ →
  ∀ᶠ H in regularApproach R a, ∀ K : Set (rationalPoints G), IsCompact K →
    ∃ C : Set (rationalPoints G), IsCompact C ∧ ∀ g,
      (rationalTwist θ).conj g (D.point (X.exp H * p)) ∈ K →
      ∃ m : rationalPoints M, j m * g ∈ C

#check RegularConjugatorStatement

end Langlands.Stabilization.Local.WeightedReal
