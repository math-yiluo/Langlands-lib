import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8IsotropyReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropy
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6IsotropyProof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7Cyclic
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7Reduction
import Langlands.GroupScheme.Rational.TypeE7MaximalTorusCocycleOrderProof
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingProof
import Langlands.GroupScheme.Rational.NumberFieldQuasiSplitInnerTypeE6CyclotomicReduction
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianTypeD4Isotropy
import Langlands.GroupScheme.Rational.TrialitarianQuadraticQuasiSplitProof
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarianProof
import Langlands.GroupScheme.Rational.QuasiSplitIsotropicTwistSplitLineReduction

/-! # `H¹ = 1` for quasi-split simply connected `E₈` over totally complex number fields

Over a totally complex number field, every cocycle of a quasi-split simply connected
absolutely almost-simple group of type `E₈` on a finite Galois field cover is trivial
(`NumberFieldTotallyComplexQuasiSplitTypeE8Statement`). This is the totally complex case of
Chernousov's theorem in type `E₈` (Platonov–Rapinchuk, Theorem 6.29 and §6.8).

The theorem `numberFieldTotallyComplexQuasiSplitTypeE8` assembles proved results: the
four-input reduction `numberFieldTotallyComplexQuasiSplitTypeE8_of_isotropyInputs`, applied to
the split-line reduction of isotropic twists, the isotropy of quadratic and of cubic pure
twists, and the vanishing for centralizers of split lines. -/

universe u

namespace Langlands.GroupScheme

/-- Vanishing for inner quasi-split groups of type `E₆` over totally complex number fields,
from the isotropy of trialitarian groups of type `D₄`, which in turn comes from the vanishing
for quasi-split trialitarian groups. -/
theorem numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing :
    NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u} :=
  numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing_of_trialitarian
    (numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit
      (numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
        totallyComplexQuasiSplitTrialitarianCocycleVanishing))

/-- Vanishing for quasi-split simply connected groups of type `E₇` over totally complex number
fields, from the order bound for maximal-torus cocycles, the cyclotomic splitting of torsion
torus cocycles and the vanishing on Galois covers of degree `2` and `3`. -/
theorem numberFieldTotallyComplexTypeE7 : NumberFieldTotallyComplexTypeE7Statement.{u} :=
  numberFieldTotallyComplexTypeE7_of_inputs typeE7MaximalTorusCocycleOrder
    numberFieldTorusCocycleCyclotomicSplitting numberFieldTotallyComplexTypeE7Cyclic

/-- **`H¹ = 1` for quasi-split simply connected `E₈` over totally complex number fields.**
Every cocycle of such a group on a finite Galois field cover is trivial. -/
theorem numberFieldTotallyComplexQuasiSplitTypeE8 :
    NumberFieldTotallyComplexQuasiSplitTypeE8Statement.{u} :=
  numberFieldTotallyComplexQuasiSplitTypeE8_of_isotropyInputs isotropicTwistSplitLineReduction
    numberFieldTotallyComplexTypeE8QuadraticTwistIsotropy
    (numberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction
      numberFieldTotallyComplexTypeE6Isotropy)
    (numberFieldTotallyComplexTypeE8SplitLineCentralizerVanishing_of_lowerRank
      numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing numberFieldTotallyComplexTypeE7)

end Langlands.GroupScheme
