import Langlands.Endoscopy.GeometricTransfer.ArchCentralMatching

/-! # Central translation of one pair of matching archimedean tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances

universe u v

/-- Forward pullback on smooth tests with compact support modulo the auxiliary kernel. -/
def translatedAux {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
    (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (w : centralPoints J) (g : auxiliaryTests S W) : auxiliaryTests S W :=
  toAux S W (Central.pullAux S W w ⟨g.val, (SetLike.ext_iff.mp (aux_eq S W) _).mpr g.property⟩)

/-- Keep the local multiplier in the orbital equality. Removing it from the
translated target restores matching with the original transfer factor.
For a family containing the identity this gives an equivalent existence
criterion with a common auxiliary witness. -/
def CentralTranslationStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : SourceData α)
    (E : Auxiliary θ φ) (S : StableData E) (b : N.Pairs E → ℂˣ)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
    (∀ g : auxiliaryTests S W, Matches N D S b f g →
      ∀ (z : centralPoints G) (w : centralPoints J) (a : ℂˣ),
        Central.Aligned D.toMeasures z → Central.Aligned S.toMeasures w →
        Central.Compatible N b z w a →
        (∀ (δ : N.rows E) (R : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val),
          stableOrbitalIntegral S δ.val T (translatedAux S W w g) =
            (a : ℂ) * transferSum N D b δ.val R (Central.pull V z f)) ∧
        Matches N D S b (Central.pull V z f) ((a⁻¹ : ℂˣ).val • translatedAux S W w g)) ∧
    ∀ {I : Type v} (z : I → centralPoints G) (w : I → centralPoints J) (a : I → ℂˣ),
      (∃ i, z i = 1 ∧ w i = 1 ∧ a i = 1) →
      (∀ i, Central.Aligned D.toMeasures (z i)) → (∀ i, Central.Aligned S.toMeasures (w i)) →
      (∀ i, Central.Compatible N b (z i) (w i) (a i)) →
      ((∃ g : auxiliaryTests S W, Matches N D S b f g) ↔
        ∃ g : auxiliaryTests S W, ∀ i, Matches N D S b (Central.pull V (z i) f)
          (((a i)⁻¹ : ℂˣ).val • translatedAux S W (w i) g))

end Langlands.Endoscopy.Transfer.Archimedean
