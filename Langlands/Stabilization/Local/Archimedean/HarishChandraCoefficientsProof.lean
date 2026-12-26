import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficientsRational
import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficientsLimit
import Langlands.Stabilization.Local.Archimedean.HarishChandraMapProof

/-!
# Rationality and decay of the coefficients of Harish-Chandra's map

This module proves `HarishChandraCoefficientsStatement`, the lemma of Moeglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, IX.1.5: along a twisted torus the
coefficients of Harish-Chandra's map are rational (part (i)) and tend to zero (part (ii)).
Both parts are deduced from Harish-Chandra's isomorphism `harishChandraMap_isomorphism`.
-/

namespace Langlands.Stabilization.Local.Archimedean

universe v

/-- Rationality and decay of the coefficients of Harish-Chandra's map along a twisted torus. -/
theorem harishChandraCoefficients : HarishChandraCoefficientsStatement.{v} :=
  ⟨harishChandraCoefficientsRational_of_harishChandraMap harishChandraMap_isomorphism,
    harishChandraCoefficientsLimit_of_harishChandraMap harishChandraMap_isomorphism⟩

end Langlands.Stabilization.Local.Archimedean
