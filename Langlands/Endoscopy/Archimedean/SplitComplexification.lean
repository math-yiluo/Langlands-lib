import Langlands.Endoscopy.Archimedean.PaleyWienerEstimate

/-! # Orthogonal transport on complex split parameters -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean

namespace PW

/-- The real form of the split parameter space in orthonormal coordinates. -/
abbrev RealCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real coordinates viewed in their complexification. -/
def realInclusion {n : ℕ} (x : RealCoordinates n) : Parameter n :=
  WithLp.toLp 2 fun i => (x i : ℂ)

/-- A complex isometry agrees with the specified real map on real vectors. -/
def ExtendsReal {n m : ℕ} (e : RealCoordinates n ≃ₗᵢ[ℝ] RealCoordinates m)
    (u : Parameter n ≃ₗᵢ[ℂ] Parameter m) : Prop :=
  ∀ x, u (realInclusion x) = realInclusion (e x)

end PW

open PW

/-- Orthogonal transport has a unique unitary extension, compatible with
real projection and the pairing used for exponential twists. -/
def SplitComplexificationStatement : Prop :=
  ∀ {n m : ℕ} (e : RealCoordinates n ≃ₗᵢ[ℝ] RealCoordinates m),
    (∃! u : Parameter n ≃ₗᵢ[ℂ] Parameter m, ExtendsReal e u) ∧
    ∀ u : Parameter n ≃ₗᵢ[ℂ] Parameter m, ExtendsReal e u →
      (∀ z, realPart (u z) = u (realPart z)) ∧
      ∀ (z : Parameter n) (x : RealCoordinates n),
        ∑ i, u z i * realInclusion (e x) i = ∑ i, z i * realInclusion x i

end Langlands.Endoscopy.Archimedean
