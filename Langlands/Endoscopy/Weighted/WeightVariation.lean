import Langlands.Endoscopy.Weighted.SignedProjection
import Langlands.LinearAlgebra.GMFamiliesFaceTheta

/-! # First variation of the chamber weight along signed heights -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One-dimensional cones modulo the center. Their Levi root systems have
relative rank one less than the original relative rank. -/
def rayFaces (R : Finset E) (a : Submodule ℝ E) : Finset (Finset E) :=
  (faces R a).filter fun Q =>
    finrank ℝ (relativeSpace (leviRoots R Q) a) + 1 = finrank ℝ (relativeSpace R a)

/-- Unit vectors pointing into the indicated rays. -/
def UnitRays (R : Finset E) (a : Submodule ℝ E) (N : Finset E → E) : Prop :=
  ∀ Q ∈ rayFaces R a, N Q ∈ relativeSpace R a ∧ ‖N Q‖ = 1 ∧ posSet R (N Q) = Q

/-- The Gram covolume in `theta` absorbs the length of the projection of
the omitted simple root on the corresponding unit ray. -/
def ChamberBoundaryStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    (∃ N, UnitRays R a N) ∧ ∃ Λ ∈ weightRegular R a,
      (∀ Q ∈ rayFaces R a, Λ ∈ weightRegular (leviRoots R Q) a) ∧
      ∀ N, UnitRays R a N → ∀ P ∈ parabolics R a, ∀ y : a,
        Complex.I * (Λ y : ℂ) * (theta a P Λ)⁻¹ =
          ∑ Q ∈ rayFaces R a with Q ⊆ P,
            (⟪N Q, (y : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R Q) Λ)⁻¹

/-- The spectral weight on the Levi root system of a face. -/
def onFace (R : Finset E) (a : Submodule ℝ E) (H : Finset E → a) (Q : Finset E) : ℂ :=
  twistedWeight (leviRoots R Q) a (fun S => H (Q ∪ S))

/-- A derivative in any signed direction. The projection `k Q` used here
is the common value of the direction on that face after projection. -/
def FirstVariationStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (H K : Finset E → a), SignedHeight R a H → SignedHeight R a K →
    ∀ (N : Finset E → E), UnitRays R a N →
    ∀ (k : Finset E → E), (∀ Q ∈ rayFaces R a, ∀ P ∈ parabolics R a, Q ⊆ P →
      k Q = (faceSpace R a Q).starProjection (K P : E)) →
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => twistedWeight R a (H + s • K))
      (-(∑ Q ∈ rayFaces R a, (⟪N Q, k Q⟫ : ℂ) * onFace R a (H + t • K) Q)) t

def WeightVariationStatement : Prop := ChamberBoundaryStatement.{u} ∧ FirstVariationStatement.{u}

end Langlands.Endoscopy.Weighted.ChamberWeight
