import Langlands.Endoscopy.Transfer.ArchimedeanCentralAverage

/-! # Finite interpolation for archimedean stable orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances

universe u

/-- The image on finitely many regular classes is cut out by the inverse-character
relations for geometric conjugacy after rational central translation. -/
def StableInterpolationStatement : Prop :=
  CentralAverageStatement.{u} →
  ∀ {F : Type u} [RCLike F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E), S.Coherent →
    ∀ (I : Type u) (d : I → Regular φ) (T : ∀ i, StableRepresentatives φ (d i))
      (s : Finset I) (v : I → ℂ) (U : Set (rationalPoints H)),
      IsOpen U → (∀ i ∈ s, E.project (d i).val ∈ U) →
      ((∃ g : auxiliaryTests S W, Function.support g.val ⊆ E.project ⁻¹' U ∧
          ∀ i ∈ s, stableOrbitalIntegral S (d i) (T i) g = v i) ↔
        ∀ i ∈ s, ∀ j ∈ s, ∀ c : rationalPoints E.C.toGrp,
          geometricConjugate φ (E.includeCenter c * (d i).val) (d j).val →
            v j = ((S.χ c)⁻¹ : ℂˣ).val * v i)

end Langlands.Endoscopy.Transfer.Archimedean
