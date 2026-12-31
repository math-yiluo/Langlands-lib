import Langlands.BruhatTits.Cartan.CentralizerValuation
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Rational characters and orthogonality to the split center -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace BruhatTits.Cartan

universe u

/-- Evaluation identifies central directions with real-valued additive
functionals on rational characters. Its kernel on the full apartment is
orthogonal to the center for every invariant Euclidean metric. -/
def CentralApartmentPairingStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G), IsConnectedReductive G → ∀ hi : IsMaximalSplitTorus i,
    haveI := hi.isSplitSubtorus.mono
    Function.Bijective ((restrictionEvaluation i).domRestrict (relativeCentralDirections i)) ∧
    ∀ {n : ℕ} (e : V T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ (w : normalizerPoints i) x y,
        ⟪e (normalizerAction i w x), e (normalizerAction i w y)⟫ = ⟪e x, e y⟫) →
      ∀ x, restrictionEvaluation i x = 0 ↔
        ∀ y ∈ relativeCentralDirections i, ⟪e y, e x⟫ = 0

#check CentralApartmentPairingStatement

end Langlands.Stabilization.Local.WeightedPadic
