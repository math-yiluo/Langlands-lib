import Langlands.Automorphic.CuspidalArchimedeanGenericComponentReduction
import Langlands.Automorphic.PlaceComponentExistence
import Langlands.Automorphic.CuspidalWhittaker.PlaceWhittaker

/-!
# Generic archimedean components of cuspidal realizations

A proof of `Langlands.Automorphic.CuspidalArchimedeanGenericComponentStatement`: the Library's
implication `cuspidalArchimedeanGenericComponentBridge` applied to the existence of irreducible
admissible place components (`cuspidalArchimedeanIrreducibleAdmissibleComponent`) and to the
place Whittaker functionals of cuspidal realizations (`cuspidalArchimedeanWhittakerFunctional`).
See the paired Markdown.
-/

universe u

namespace Langlands.Automorphic

/-- **Generic archimedean components of cuspidal realizations.** Every actual cuspidal
realization of `GL_{r+1}` over a number field `F` with compact adele quotient contains, at
every real place, an irreducible admissible generic `(𝔤𝔩_{r+1}(ℝ), O(r+1))`-module and, at
every complex place, an irreducible admissible generic `(𝔤𝔩_{r+1}(ℂ), U(r+1))`-module,
compatibly with its place actions. -/
theorem cuspidalArchimedeanGenericComponent :
    CuspidalArchimedeanGenericComponentStatement.{u} :=
  cuspidalArchimedeanGenericComponentBridge cuspidalArchimedeanIrreducibleAdmissibleComponent
    cuspidalArchimedeanWhittakerFunctional

end Langlands.Automorphic
