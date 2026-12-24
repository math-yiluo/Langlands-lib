import Langlands.Endoscopy.Cover.BorelPresentation
import Langlands.GroupScheme.Torus.Induced

/-! # Rational factorization through the simply connected group and a Borel torus -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- The inducedness and rational surjectivity in the proof of Lemma 2.3.2. -/
def RationalFactorizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) (a : Choice k G),
    IsAdmissibleChoice k G a → IsInducedTorus a.scTorus ∧ HasRationalFactorization k G a

end Langlands.Endoscopy.Cover
