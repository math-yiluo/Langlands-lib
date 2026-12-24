import Langlands.Endoscopy.GeometricTransfer.ArchTranspose

/-! Smooth localization of the matching equations for a single datum. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances

universe u v w

namespace Localization
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]
  {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  (C : Parameters N E V W P Q)

/-- Boundedness is required only on rows with rational matches. -/
def CompactOver : Prop :=
  ∀ K : Set P, IsCompact K → ∃ L : Set Q, IsCompact L ∧
    ∀ δ : N.rows E, ∀ p : Regular α, p.val ∈ N.locus E δ.val →
      C.src p.val ∈ K → C.tgt (E.project δ.val.val) ∈ L

variable (D : SourceData α) (S : StableData E) (b : N.Pairs E → ℂˣ)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ δ : N.rows E, StableRepresentatives φ δ.val)

/-- Compact bound for the parameter support of the transferred orbital sums. -/
def Bounded (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : Prop :=
  ∃ L : Set Q, IsCompact L ∧ ∀ δ : N.rows E,
    transferSum N D b δ.val (R δ) f ≠ 0 → C.tgt (E.project δ.val.val) ∈ L

/-- One auxiliary test gives the matching values on all rows sufficiently near `t`. -/
def Germ (t : Q) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : Prop :=
  ∃ g : auxiliaryTests S W,
    ∀ᶠ δ in comap (fun δ : N.rows E => C.tgt (E.project δ.val.val)) (𝓝 t),
      stableOrbitalIntegral S δ.val (T δ) g = transferSum N D b δ.val (R δ) f

end Localization

open Langlands.Endoscopy.Transfer.Archimedean.Localization

/-- Transfer for one test is equivalent to local realization with bounded row support.
With compactness over the source one may localize the source test as well. -/
def LocalizationStatement : Prop :=
  OrbitalStatement.{u} → MatchingStatement.{u} →
  ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : SourceData α)
    (E : Auxiliary θ φ) (S : StableData E) (b : N.Pairs E → ℂˣ),
    FactorLaw N D S b → CompatibleMeasures N D S →
    ∀ {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      (C : Parameters N E V W P Q) (R : ∀ δ : N.rows E, N.Representatives E δ.val)
      (T : ∀ δ : N.rows E, StableRepresentatives φ δ.val),
      (∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
        (∃ g : auxiliaryTests S W, Matches N D S b f g) ↔
          Bounded C D b R f ∧ ∀ t, Germ C D S b R T t f) ∧
      (CompactOver C →
        ((∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
          ∃ g : auxiliaryTests S W, Matches N D S b f g) ↔
          ∀ t : Q, ∃ U ∈ 𝓝 (C.norm t), ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
            tsupport f.val ⊆ C.src ⁻¹' U → Germ C D S b R T t f))

end Langlands.Endoscopy.Transfer.Archimedean
