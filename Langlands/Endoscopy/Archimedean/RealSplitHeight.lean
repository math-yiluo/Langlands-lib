import Langlands.Endoscopy.Archimedean.SplitCharacterDuality
import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Endoscopy.Archimedean.SplitComplexification
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient
import Langlands.Geometry.Building.CocharacterUniformizer

/-! # Real logarithmic height for the spectral twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer MW PW CocharacterUniformizer
open Langlands.Stabilization.Local.WeightedReal (realHeight)
open scoped SimultaneousTransfer.PointInstances

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}

/-- The projected group height, characterized on invariant rational characters. -/
def IsSplitHeight (C : SplitCenter θ) (h : rationalPoints G → C.parameters) : Prop :=
  ∀ g χ, characterRestrict θ.hom χ = χ →
    splitEval C χ (h g) = Real.log |(rationalCharacterEval χ g : ℝ)|

/-- Existence and uniqueness, values along cocharacters and compatibility with
both the orbital coordinates and the height used to twist representations. -/
def RealSplitHeightStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left],
    IsConnectedReductive G → ∀ {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ (C : SplitCenter θ), (∃! h, IsSplitHeight C h) ∧
    ∀ h, IsSplitHeight C h →
      (∀ g k, h (g * k) = h g + h k) ∧
      (∀ g, h (rationalPoints.map θ.hom g) = h g) ∧
      (∀ (ν : cocharacterLattice C.torus) (t : ℝˣ),
        h (rationalPoints.map C.i (cocharacterPoints ℝ C.torus ν t)) =
          Real.log |(t : ℝ)| ⊗ₜ[ℤ] ν) ∧
      (∀ {m : ℕ} (χ : Fin m → {c : rationalCharacters G // characterRestrict θ.hom c = c})
        (b : C.parameters) g, realHeight χ (fun i => splitEval C (χ i).val b) g =
          fun i => splitEval C (χ i).val (b + h g)) ∧
      ∀ {n : ℕ} (e : C.parameters ≃ₗ[ℝ] RealCoordinates n) (b : C.parameters),
        Continuous (e ∘ h) ∧
        ∃! H : Height (rationalTwist θ) n,
          (∀ g, H.group g = realInclusion (e (h g))) ∧
          (∀ x, H.space x = realInclusion (e (b + h x)))

end Langlands.Endoscopy.Archimedean
