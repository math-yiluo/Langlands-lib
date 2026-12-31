import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # Compact control through real equisingular perturbations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Equisingularity gives continuity of the discriminant along the split perturbation
and uniform compact control of both the conjugator modulo the Levi and the
unperturbed conjugate. -/
def EquisingularConjugatorStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M) : Prop :=
  let B := rationalTwist θ
  let j := rationalPoints.map D.j
  let y := fun H => D.point (X.exp H * p)
  Equisingular D (X.C p) →
    Tendsto (fun H => realDiscriminantRoot θ (y H)) (𝓝 0)
      (𝓝 (realDiscriminantRoot θ (D.point p))) ∧
    ∀ K : Set (rationalPoints G), IsCompact K →
      ∃ L T : Set (rationalPoints G), IsCompact L ∧ IsCompact T ∧
        ∀ᶠ H in 𝓝 (0 : a), ∀ g, B.conj g (y H) ∈ K →
          (∃ m : rationalPoints M, j m * g ∈ L) ∧ B.conj g (D.point p) ∈ T

#check EquisingularConjugatorStatement

end Langlands.Stabilization.Local.WeightedReal
