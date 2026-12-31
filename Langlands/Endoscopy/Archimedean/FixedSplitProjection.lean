import Langlands.Endoscopy.Archimedean.RealSplitComponent
import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Projection from the ordinary split center and the fixed split subgroup -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.RealReductive
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer MW PW RealTorusSpace
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe d

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}

/-- The map dual to restriction to invariant rational characters. -/
def IsSplitProjection (A : SplitCenter (Iso.refl G)) (C : SplitCenter θ)
    (P : A.parameters →ₗ[ℝ] C.parameters) : Prop :=
  ∀ v χ, characterRestrict θ.hom χ = χ → splitEval C χ (P v) = splitEval A χ v

/-- Projection of ordinary heights and passage from an ordinary real split
component to the fixed split subgroup for the rational twisted space. -/
def FixedSplitProjectionStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ (A : SplitCenter (Iso.refl G)) (C : SplitCenter θ),
      (∃! P, IsSplitProjection A C P) ∧
      (∀ P, IsSplitProjection A C P →
        (∀ (d : A.torus ⟶ A.torus) (u : C.torus ⟶ A.torus),
          CommGroupScheme.groupHom d ≫ A.i = A.i ≫ θ.hom →
          CommGroupScheme.groupHom u ≫ A.i = C.i →
          (∀ v, P (cocharacterMapReal d v) = P v) ∧
          (∀ w, P (cocharacterMapReal u w) = w)) ∧
        ∀ a h, IsSplitHeight A a → IsSplitHeight C h → ∀ g, P (a g) = h g) ∧
      (∀ g, g ∈ realSplitPart C ↔ g ∈ realSplitPart A ∧ rationalPoints.map θ.hom g = g) ∧
      ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
        [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
        (R : RealReductiveGroup 𝔸 (rationalPoints G)),
        (R.splitComponent : Set (rationalPoints G)) = realSplitPart A →
        (fixedSplit R (rationalTwist θ) : Set (rationalPoints G)) = realSplitPart C ∧
        ∀ h, IsSplitHeight C h → ∀ {n : ℕ} (e : C.parameters ≃ₗ[ℝ] RealCoordinates n)
          (H : Height (rationalTwist θ) n), (∀ g, H.group g = realInclusion (e (h g))) →
          H.SplitCoordinates R

end Langlands.Endoscopy.Archimedean
