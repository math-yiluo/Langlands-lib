import Langlands.Endoscopy.Archimedean.RealSplitHeight
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # The real split component in spectral coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer MW PW
open scoped SimultaneousTransfer.PointInstances

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}

theorem realSplitAffine (C : SplitCenter θ) : IsAffine C.torus.toGrp.X.left :=
  have := C.central.1.1.isAffineHom
  isAffine_of_isAffineHom C.torus.toGrp.X.hom

attribute [local instance] realSplitAffine

/-- The real identity component of the fixed split central torus, mapped into the group. -/
def realSplitPart (C : SplitCenter θ) : Set (rationalPoints G) :=
  rationalPoints.map C.i '' connectedComponent (1 : rationalPoints C.torus.toGrp)

/-- The real group height identifies the real split component with its vector
space. In spectral coordinates its image is exactly the real form. -/
def RealSplitComponentStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left],
    IsConnectedReductive G → ∀ {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ (C : SplitCenter θ) (h : rationalPoints G → C.parameters), IsSplitHeight C h →
    ∀ {n : ℕ} (e : C.parameters ≃ₗ[ℝ] RealCoordinates n),
      (∃ E : (connectedComponent (1 : rationalPoints C.torus.toGrp)) ≃ₜ RealCoordinates n,
        ∀ a, E a = e (h (rationalPoints.map C.i a.val))) ∧
      (∃ E : (realSplitPart C) ≃ₜ RealCoordinates n, ∀ g, E g = e (h g.val)) ∧
      ∀ H : Height (rationalTwist θ) n, (∀ g, H.group g = realInclusion (e (h g))) →
        Set.BijOn H.group (realSplitPart C) {x | PW.realPart x = x}

end Langlands.Endoscopy.Archimedean
