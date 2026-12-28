import Langlands.Stabilization.Spectral.WeightedFrame
import Langlands.Global.InfiniteAdelicLeviWeightBasisStatement

/-! # Contracting two differentials on a parabolic quotient -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Geometry.Manifold

namespace Langlands.Stabilization.Spectral

/-- A differential on the unipotent quotient represented along the Levi by
the trace pairing with a Levi vector contracts against a second differential
as evaluation on that vector. The signs disappear when the first differential
kills the distinguished directions of the conjugated frame. -/
def ParabolicContractionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G Q M U : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [IsAffine Q.X.left] [IsAffine M.X.left]
    (q : Q ⟶ G) (u : U ⟶ Q) (l : M ⟶ Q), IsConnectedReductive G →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical u →
    IsRationalLeviSubgroup l →
    ∀ {d e N n : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
      (hm : SmoothOfRelativeDimension e M.X.hom)
      (ρ : MatrixRepresentation G (Fin N)) (X : Fin n → smoothModel F d)
      (J : Finset (Fin n)) (k : InfiniteAdelicGroupPoints F G),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothChartedSpace F M hm
    letI := smoothLieGroup F G hs
    let R := CommAlgCat.of F (NumberField.InfiniteAdeleRing F)
    let I := 𝓘(ℝ, smoothModel F d)
    let L := mfderiv 𝓘(ℝ, smoothModel F e) I (M.affinePointsTarget (l ≫ q) R) 1
    let Z := fun i => groupTangentConjugation I k (X i)
    ∀ (A : smoothModel F e) (D : smoothModel F d →ₗ[ℝ] ℝ) (E : smoothModel F d →ₗ[ℝ] ℂ),
      (∀ Y : smoothModel F d,
        (∑ i, ((if i ∈ J then -1 else 1) * weightedTangentPairing hs ρ Y (X i)) • X i) = Y) →
      (∀ Y : smoothModel F e, D (L Y) = weightedTangentPairing hs ρ (L A) (L Y)) →
      (∀ c : ℝ → InfiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ) I ∞ c → c 0 = 1 →
        (∀ s, c s ∈ Set.range (U.affinePointsTarget (u ≫ q) R)) →
        D (mfderiv 𝓘(ℝ) I c 0 1) = 0 ∧ E (mfderiv 𝓘(ℝ) I c 0 1) = 0) →
      (∀ i ∈ J, D (Z i) = 0) →
      (∑ i, Complex.ofReal (D (Z i)) * E (Z i)) = E (L A)

end Langlands.Stabilization.Spectral
