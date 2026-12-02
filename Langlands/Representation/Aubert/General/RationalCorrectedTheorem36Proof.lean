import Langlands.Representation.Aubert.General.RationalCorrectedExactnessReduction
import Langlands.Representation.Aubert.General.RationalCorrectedGradedTransitionProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryExactnessDetection
import Langlands.GroupScheme.Rational.RationalBruhatProof

/-! # Corrected Theorem 3.6 on the actual rational-point smooth category: proof

Aubert (1995), Théorème 3.6, in the corrected form of the 1996 erratum
(Théorème, display (∗), printed p. 4687), for the literal rational-point group
`RationalPoint k G.X` of every connected reductive group over every
nonarchimedean local field, with every displayed structural premise of
`RationalCorrectedTheorem36Statement` kept. The proof applies the conditional
reduction `rationalCorrectedTheorem36_of_inputs` to five proved theorems.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- **Corrected Theorem 3.6 on the actual smooth support category** (Aubert
1995, Théorème 3.6, corrected by the 1996 erratum, Théorème, display (∗),
p. 4687). For every nonarchimedean local field `k`, every connected reductive
group scheme over `k` with a maximal split torus and generic cocharacter, under
the displayed structural premises of the statement, every linear order on the
simple relative roots and every standard `I`, every smooth complex
representation `E` with carrier in universe `max (u + 1) v` that lies in the
actual support category `Alg({I})` has an actual normalized complex that is
exact strictly before its retained terminal term. The universes `u` and `v`
are independent, and the theorem has no hypotheses of its own. -/
theorem rationalCorrectedTheorem36 : RationalCorrectedTheorem36Statement.{u, v} :=
  rationalCorrectedTheorem36_of_inputs.{u, v}
    { bruhat := Langlands.GroupScheme.rationalBruhat.{u}
      gradedVanishing := rationalCorrectedGradedVanishing.{u, v}
      gradedTransition := rationalCorrectedGradedTransitionStatement.{u, v}
      inductionJacquet := rationalSupportCategoryInductionJacquet.{u, v}
      exactnessDetection := rationalSupportCategoryExactnessDetection.{u, v} }

end Langlands.Aubert.General.RationalPointFamily
