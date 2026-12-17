import Langlands.AlgebraicGeometry.NormalizationKernel
import Langlands.AlgebraicGeometry.NormalizationModuli

/-! # Specialization of Serre's delta for finite flat covers of curves -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- For geometric points in specialization order, the additive normalization
defect of the more general fibre is no larger than that of the special fibre.
The normalizations of the two fibres are taken independently. -/
def SerreDeltaSpecializationStatement : Prop :=
  ∀ (A X Y : Scheme.{u}) [AlgebraicGeometry.IsNoetherian A] (q : Y ⟶ X) (x : X ⟶ A),
    IsGenericallyEtaleCurveCover q x →
    ∀ (K L : Type u) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
      (a : Spec (CommRingCat.of K) ⟶ A) (b : Spec (CommRingCat.of L) ⟶ A)
      (Z W : Scheme.{u}) (ξ : Z ⟶ pullback (q ≫ x) a) (η : W ⟶ pullback (q ≫ x) b),
      IsCurveNormalization ξ → IsCurveNormalization η →
      a (IsLocalRing.closedPoint K) ⤳ b (IsLocalRing.closedPoint L) →
        serreDelta (pullback.snd (q ≫ x) a) ξ ≤ serreDelta (pullback.snd (q ≫ x) b) η

end Langlands.AlgebraicGeometry
