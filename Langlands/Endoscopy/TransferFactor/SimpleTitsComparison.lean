import Langlands.Endoscopy.TransferFactor.SplittingInvariant
import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # Canonical simple representatives in a rational splitting -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- Rank-one comparison for LS §2.1. The normalizing-product test allows an extra
identity in characteristic two. The canonical simple representatives themselves are
permuted by the Galois action on the simple roots. -/
def SimpleTitsComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G),
    IsRationalSplitting d →
      (∀ (a : d.toSplitPinning.base.support) (n : rationalPoints
          ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)),
        IsSimpleTitsElement d.toSplitPinning a n →
          n = (d.toSplitPinning.titsNormalizerPoint a).val ∨ ((2 : K) = 0 ∧ n = 1)) ∧
      ∀ (σ : K ≃ₐ[F] K) (a b : d.toSplitPinning.base.support),
        (d.galoisAction σ).indexEquiv a = b →
          σ • basePoints F K G (d.toSplitPinning.titsNormalizerPoint a).val =
            basePoints F K G (d.toSplitPinning.titsNormalizerPoint b).val

end Langlands.Endoscopy.TransferFactor
