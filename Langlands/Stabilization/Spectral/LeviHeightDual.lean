import Langlands.Stabilization.Spectral.WeightedFrame
import Langlands.Global.AdelicStandardPositiveLog
import Langlands.Global.AdelicSplitCentreTangentDecomposition

/-! # Dual height functional for a split Levi direction -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

namespace Langlands.Stabilization.Spectral

/-- A prescribed parabolic log height is realized by a positive central ray
in the Levi. Pairing its velocity against a Levi direction with the ambient
trace form factors through the parabolic log height of that direction. -/
def LeviHeightDualStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
    {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
    ∀ v : RealCharacterDual F (fam.P Q),
    letI := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    letI := smoothChartedSpace F (fam.M Q) (fam.leviSmooth Q)
    let I := 𝓘(ℝ, smoothModel F (fam.leviDim Q))
    let j := fam.l Q ≫ fam.p Q
    let L := mfderiv I 𝓘(ℝ, smoothModel F d)
      ((fam.M Q).affinePointsTarget j (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))) 1
    let p := fun x => AdelicGroupPoints.map F (fam.M Q) (fam.P Q) (fam.l Q)
      (ofInfinite F (fam.M Q) x)
    ∃ (c : ℝ → InfiniteAdelicGroupPoints F (fam.M Q)) (ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ),
      ContMDiff 𝓘(ℝ) I ∞ c ∧ c 0 = 1 ∧ (∀ s t, c (s + t) = c s * c t) ∧
      (∀ t, ofInfinite F (fam.M Q) (c t) ∈ canonicalSubgroup F (fam.M Q)) ∧
      (∀ t, p (c t) ∈ fam.positiveSplitComponent Q) ∧
      (∀ t, characterLog F (fam.P Q) (p (c t)) = t • v) ∧
      ∀ b : ℝ → InfiniteAdelicGroupPoints F (fam.M Q), ContMDiff 𝓘(ℝ) I ∞ b → b 0 = 1 →
        (∀ s t, b (s + t) = b s * b t) → ∀ t : ℝ,
        ℓ (characterLog F (fam.P Q) (p (b t))) = t * weightedTangentPairing hs ρ
          (L (mfderiv 𝓘(ℝ) I c 0 1)) (L (mfderiv 𝓘(ℝ) I b 0 1))

end Langlands.Stabilization.Spectral
