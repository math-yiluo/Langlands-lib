import Langlands.Representation.Plancherel.ParabolicCharacterDecayProof
import Langlands.Representation.Plancherel.RationalCoefficientModerateGrowthProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # The conditional finite-length standard intertwining theorem

Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)* (2003), Théorème IV.1.1, in the conditional actual-point form
`ConditionalParabolicIntertwiningStatement`. The proof applies the reduction
`conditionalParabolicIntertwiningStatement_of_statements` to the proved
coefficientwise moderate growth theorem (Waldspurger, Corollary I.4.4), the
relative root system and the detection of nonzero rational characters by
central split tori.
-/

universe u uV uW

namespace Langlands.Plancherel

/-- **Waldspurger IV.1.1, conditional actual-point form.** For every nonarchimedean
local field, connected reductive group, pair of compatible common-Levi parabolic root
presentations with the displayed radical, compact-subgroup and quotient-Haar data, and
every admissible finite-length smooth inducing representation: the radicals are
unimodular, the squared-modulus identity holds, one real threshold gives a nonempty open
full-root cone with open orbit image, the standard integral has full source domain on the
whole saturated orbit region, the compact-picture family is rational there with one
nonvanishing denominator, and full domain and the naturality square transfer to every
equivalent representative. -/
theorem conditionalParabolicIntertwining :
    ConditionalParabolicIntertwiningStatement.{u, uV, uW} :=
  conditionalParabolicIntertwiningStatement_of_statements
    rationalCoefficientModerateGrowth
    GroupScheme.relativeRootSystem
    GroupScheme.centralSplitTorusCharacter

end Langlands.Plancherel
