import Langlands.Endoscopy.Transfer.ArchimedeanParabolic
import Langlands.Endoscopy.Transfer.ArchimedeanMatching

/-! # Parabolic descent on auxiliary spaces over the archimedean fields -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold NNReal
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

section Charts

variable {F : Type u} [RCLike F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}

/-- Comparison at an individual orbit with the specified normalization scalars. -/
def OrbitComparison (P : ParabolicChart (rationalTwist φ) (rationalTwist ψ))
    (S : Measures φ) (T : Measures ψ) (q : Regular φ) (p : Regular ψ)
    (dJ dN : ℂ) : Prop :=
  P.j p.val = q.val ∧
  (∃ e : (rationalTwist ψ).centralizer p.val ≃ₜ* (rationalTwist φ).centralizer q.val,
    (∀ a, (e a).val = P.i a.val) ∧ MeasurePreserving e (T.orbit p).dh (S.orbit q).dh) ∧
  ∃ a : ℝ≥0, P.Jacobian p.val a ∧ dJ = dN * (P.root p.val : ℂ) * (a : ℂ)

/-- A chart upstairs with a closed product embedding after projection
and an identification of central kernels. -/
structure AuxiliaryParabolic (E : Auxiliary θ φ) (B : Auxiliary σ ψ) where
  chart : ParabolicChart (rationalTwist φ) (rationalTwist ψ)
  center : B.C ≅ E.C
  central : ∀ c, chart.i (B.includeCenter c) =
    E.includeCenter (rationalPoints.map (CommGroupScheme.groupHom center.hom) c)
  down : rationalPoints M → rationalPoints H
  project : ∀ y, E.project (chart.j y) = down (B.project y)
  product : Topology.IsClosedEmbedding (fun z : rationalPoints M × chart.U =>
    (rationalTwist θ).right (down z.1) (E.project z.2.val))

variable {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (P : AuxiliaryParabolic E B)
  (S : StableData E) (T : StableData B)

/-- A one-to-one comparison of the two stable transversals at a common row. -/
def AuxiliaryParabolic.Common (q : Regular φ) (p : Regular ψ)
    (R : StableRepresentatives φ q) (L : StableRepresentatives ψ p) : Prop :=
  P.chart.j p.val = q.val ∧ ∃ e : ↥L.reps ≃ ↥R.reps, ∀ x,
    OrbitComparison P.chart S.toMeasures T.toMeasures (e x).val x.val
      (targetRoot q) (targetRoot p)

end Charts

/-- The constant term on the auxiliary group preserves smoothness and the inverse
central character, has compact projected support and gives stable descent. -/
def AuxiliaryParabolicStatement : Prop :=
  OrbitalStatement.{u} → ParabolicStatement.{u} →
  ∀ {F : Type u} [RCLike F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
    [ChartedSpace W (rationalPoints N)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints N)]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (P : AuxiliaryParabolic E B)
    (S : StableData E) (T : StableData B),
    T.χ = S.χ.comp (rationalPoints.map (CommGroupScheme.groupHom P.center.hom)) →
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun y => (P.chart.root y : ℂ)) →
    ContMDiff (𝓘(ℝ, W).prod (𝓘(ℝ, V).prod 𝓘(ℝ, V))) 𝓘(ℝ, V) ∞
      (fun z : rationalPoints N × rationalPoints J × rationalPoints J =>
        (rationalTwist φ).conj z.2.2 ((rationalTwist φ).right (P.chart.j z.1) z.2.1)) →
    ∃ A : auxiliaryTests S V →ₗ[ℂ] auxiliaryTests T W,
      (∀ g, (A g).val = P.chart.constant 1 g.val) ∧
      (P.chart.Iwasawa S.dg T.dg → ∀ q p R L, P.Common S T q p R L →
        ∀ g, (targetRoot p : ℂ) * stableOrbitalIntegral T p L (A g) =
          (targetRoot q : ℂ) * stableOrbitalIntegral S q R g)

end Langlands.Endoscopy.Transfer.Archimedean
