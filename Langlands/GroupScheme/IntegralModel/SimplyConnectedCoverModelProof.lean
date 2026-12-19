import Langlands.GroupScheme.IntegralModel.LocalSimplyConnectedCover
import Langlands.GroupScheme.Reductive.StrictlyHenselianSimplyConnectedCover

/-! # Reductive models of the simply connected derived cover and of a maximal torus in it -/

universe u

namespace Langlands.GroupScheme

/-- **Reductive models of the simply connected derived cover** (Waldspurger, Math. Ann. 343
(2009), §4.4): the simply connected cover of the derived group of a group with a reductive model
over the integers of a nonarchimedean local field has a reductive model mapping to the given one,
with the preimage of its integral points, and a maximal torus over a given one with a reductive
model. -/
theorem simplyConnectedCoverModel : SimplyConnectedCoverModelStatement.{u} :=
  simplyConnectedCoverModel_of_strictlyHenselianSimplyConnectedCentralCover
    fun A _ _ _ G hG hss => exists_simplyConnectedCentralCover_of_strictlyHenselian A G hG hss

end Langlands.GroupScheme
