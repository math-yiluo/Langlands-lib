import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Rational.TorusWeightLie
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Characteristic polynomials and integral toral tangents -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
universe u v

/-- Over an algebraically closed field the coefficients of the scaled
differential in a faithful torus representation detect integrality of
all scaled character differentials. -/
def TorusSpectrumStatement : Prop :=
  ∀ (R : Type v) [CommRing R] {K : Type u} [Field K] [IsAlgClosed K] [Algebra R K]
    (T : CommGroupScheme (Spec (CommRingCat.of K))) {n : ℕ}
    (σ : MatrixRepresentation T.toGrp (Fin n)), IsSplitTorus T.toGrp → IsClosedSubgroup σ →
    ∀ (t : lieKernel T.toGrp K) (c : K),
      (∀ i, IsIntegral R ((c • σ.tangentMatrix K t).charpoly.coeff i)) ↔
      ∀ χ : characterLattice T, IsIntegral R (c * (Lie.characterValue χ t.val : DualNumber K).snd)

end Langlands.Endoscopy.Generic
