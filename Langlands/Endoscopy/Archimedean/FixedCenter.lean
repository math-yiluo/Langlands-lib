import Langlands.Endoscopy.Archimedean.LeviTraceSupport
import Langlands.Endoscopy.GeometricTransfer.ArchQuotients
import Langlands.Endoscopy.GeometricTransfer.MeasuredTransfer

/-! # The fixed central obstruction to a nonzero Paley–Wiener map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.RealReductive
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer Transfer.Archimedean GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe d u v w k y l r

/-- The action of the distinguished Levi point comes from a point in the ambient
space. This is the restriction of the adjoint action needed for the center. -/
def LeviSection.InducedTwist {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {A : Type u} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {R : RealReductiveGroup 𝔸 A}
    {χ : A →* ℂ} {J : Type k} (S : LeviSection.{u,w,d,k,y} R χ J) {X : Type v}
    (B : TwistedSpace A X) : Prop :=
  ∃ δ : X, ∀ m : S.P.leviSubgroup, (S.twist.ad S.point m : A) = B.ad δ m

/-- Nontriviality of the character on the fixed center eliminates all regular
orbital forms and all compatible Levi elliptic indices. The measured transform
then has a unique value and is a linear homeomorphism. -/
def FixedCenterStatement : Prop :=
  (∀ {A : Type u} [Group A] [TopologicalSpace A] {X : Type v} {B : TwistedSpace A X}
    {χ : A →* ℂ} (p : NormalizerLift.{u,v,w} B χ), UnitaryCharacter χ → p.Essential →
    ∀ z ∈ Subgroup.center A, B.ad p.point z = z → χ z = 1) ∧
  ∀ {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {α : G ≅ G}
    (D : SourceData α) (M : Neutral D) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (h : SourceConverges D V),
    (∀ x, ‖(D.ω x : ℂ)‖ = 1) →
    (∃ z ∈ Subgroup.center (rationalPoints G), rationalPoints.mapEquiv α z = z ∧ D.ω z ≠ 1) →
    (∀ p, source D M V h p = 0) ∧ Subsingleton (I D M V h) ∧
    ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
      [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] (R : RealReductiveGroup 𝔸 (rationalPoints G))
      {L : Type l} {J : L → Type k}
      (S : ∀ a, LeviSection.{u,w,d,k,y} R ((Units.coeHom ℂ).comp D.ω) (J a)),
      (∀ a, (S a).InducedTwist (rationalTwist α)) →
      (∀ a, IsEmpty (J a)) ∧ ∀ (P : ∀ a, PW.Data (J a)) {W : Type r} [Group W]
        (ρ : W →* (PW.Levi.Families P ≃L[ℂ] PW.Levi.Families P))
        [TopologicalSpace (I D M V h ⊗[ℂ] HaarLine.Mes (rationalPoints G))],
        ∃! e : (I D M V h ⊗[ℂ] HaarLine.Mes (rationalPoints G)) ≃L[ℂ] ↥(PW.Levi.fixed P ρ),
          ∀ x, e x = 0

end Langlands.Endoscopy.Archimedean
