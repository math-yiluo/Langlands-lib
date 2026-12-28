import Langlands.Endoscopy.Transfer.ArchimedeanLocalization
import Langlands.Endoscopy.Transfer.ArchimedeanStableInterpolation

/-! # Smooth families of archimedean matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances

universe u v w

namespace Localization

/-- After removing a common weight on the rows, each branch has a smooth
representative in parameter space. The formula also allows zero weights. -/
def SmoothValues {I : Type u} {Q : Type w} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : I → Q) (t : Q) (s : Finset I) (σ : I → I) (a y : I → ℂ) : Prop :=
  ∀ i ∈ s, ∃ m : Q → ℂ, ContDiff ℝ ∞ m ∧
    ∀ᶠ j in comap p (𝓝 t), σ j = i → y j = a j * m (p j)

/-- Finite branches with independent central rows over `t`. The values of
each stable orbital integral must be smooth with the given weights. -/
def SmoothBranches {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
    {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]
    {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (C : Parameters N E V W P Q)
    (S : StableData E) (T : ∀ i : N.rows E, StableRepresentatives φ i.val)
    (t : Q) (s : Finset (N.rows E)) (σ : N.rows E → N.rows E) (a : N.rows E → ℂ) : Prop :=
  let p := fun i : N.rows E => C.tgt (E.project i.val.val)
  (∀ i ∈ s, p i = t ∧ σ i = i ∧ a i = 1) ∧
  (∀ᶠ j in comap p (𝓝 t), σ j ∈ s) ∧
  (∀ i ∈ s, ∀ j ∈ s, ∀ c : rationalPoints E.C.toGrp,
    geometricConjugate φ (E.includeCenter c * i.val.val) j.val.val → i = j ∧ S.χ c = 1) ∧
  ∀ g : auxiliaryTests S W, SmoothValues p t s σ a (fun i => stableOrbitalIntegral S i.val (T i) g)

end Localization

open Langlands.Endoscopy.Transfer.Archimedean.Localization

/-- The exact local image of stable orbital integrals on smooth branches,
and reduction of transfer to the remaining parameters. -/
def SmoothBranchesStatement : Prop :=
  CentralAverageStatement.{u} → StableInterpolationStatement.{u} →
  ∀ {F : Type u} [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ)
    (E : Auxiliary θ φ) (S : StableData E), S.Coherent →
    ∀ {P : Type v} {Q : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      (C : Parameters N E V W P Q) (T : ∀ i : N.rows E, StableRepresentatives φ i.val),
      let p := fun i : N.rows E => C.tgt (E.project i.val.val)
      (∀ t s σ a, SmoothBranches C S T t s σ a →
        ∀ (U : Set (rationalPoints H)), IsOpen U → (∀ i ∈ s, E.project i.val.val ∈ U) →
        ∀ y : N.rows E → ℂ, SmoothValues p t s σ a y ↔
          ∃ g : auxiliaryTests S W, Function.support g.val ⊆ E.project ⁻¹' U ∧
            ∀ᶠ i in comap p (𝓝 t), stableOrbitalIntegral S i.val (T i) g = y i) ∧
      ∀ (D : SourceData α) (b : N.Pairs E → ℂˣ), FactorLaw N D S b → CompatibleMeasures N D S →
        ∀ (R : ∀ i : N.rows E, N.Representatives E i.val)
          (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (Ω : Set Q),
          (∀ t ∈ Ω, ∃ s σ a, SmoothBranches C S T t s σ a ∧
            SmoothValues p t s σ a (fun i => transferSum N D b i.val (R i) f)) →
          ((∃ g : auxiliaryTests S W, Matches N D S b f g) ↔
            Bounded C D b R f ∧ ∀ t ∉ Ω, Germ C D S b R T t f)

end Langlands.Endoscopy.Transfer.Archimedean
