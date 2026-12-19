import Langlands.Endoscopy.Weighted.IntegralFixedCoset
import Langlands.Endoscopy.Weighted.IntegralFixedCosetDescentProof
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Endoscopy.Weighted.HenselianFixedCosetTorus
import Langlands.Endoscopy.Weighted.HenselianFixedCosetUnipotent
import Langlands.GroupScheme.Dynamic.IntegralLimit
import Langlands.Endoscopy.Weighted.HenselianRegularCocharacterReductionProof
import Langlands.Endoscopy.Weighted.FixedTorusCentralizerProof

/-! # The fixed-coset assertion of Waldspurger's Lemma 5.7(i) -/

universe u

namespace Langlands.Endoscopy.Weighted

/-- The fixed-coset assertion follows from the regular-cocharacter case over strictly Henselian
rings. -/
theorem integralFixedCoset_of_regularCocharacter
    (hA : HenselianFixedCosetRegularCocharacterStatement.{u}) :
    IntegralFixedCosetStatement.{u} :=
  integralFixedCosetDescent (integralFixedCosetCompleted_of_henselian
    (henselianFixedCosetReduction GroupScheme.Dynamic.integralLimit hA henselianFixedCosetTorus
      henselianFixedCosetUnipotent))

/-- **Waldspurger, Lemma 5.7(i).** Proof of `IntegralFixedCosetStatement`. -/
theorem integralFixedCoset : IntegralFixedCosetStatement.{u} :=
  integralFixedCoset_of_regularCocharacter
    (henselianFixedCosetRegularCocharacterReduction fixedTorusCentralizer)

end Langlands.Endoscopy.Weighted
