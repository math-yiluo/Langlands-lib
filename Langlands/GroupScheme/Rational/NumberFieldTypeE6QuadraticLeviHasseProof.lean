import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProduct
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductProof
import Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseProof

/-! # The Levi Hasse statement for type `E₆` on quadratic covers

Platonov–Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, Lemma 6.33 and the
construction preceding it (printed pp. 383–385): for a simply connected group `G` of type `E₆`
over a number field `F`, a quadratic extension `E/F` over which `α₂` and `α₄` are distinguished,
and the intersection `C = P ∩ σ(P)` of a minimal parabolic subgroup `P` of `G_E` with its
Galois translate, a cocycle of `C` on `Spec E → Spec F` that is trivial at the real places of
`F` has trivial image in `G`.

The theorem `numberFieldTypeE6QuadraticLeviHasse` proves
`NumberFieldTypeE6QuadraticLeviHasseStatement` in every universe by applying
`numberFieldTypeE6QuadraticLeviHasse_of_centralProduct` to the central `A₂` product theorem
`numberFieldTypeE6QuadraticLeviCentralProduct` and the outer type `A` Hasse theorem
`numberFieldOuterTypeAHasse`.
-/

universe u

namespace Langlands.GroupScheme

/-- Platonov–Rapinchuk §6.8, Lemma 6.33: let `G` be a simply connected absolutely almost-simple
group of type `E₆` over a number field `F`, let `E/F` be a finite Galois extension over which
the vertices `α₂` and `α₄` of every `E₆`-numbered actual Tits index of `G_E` are distinguished,
and let `t : C ⟶ G` satisfy `IsQuadraticOppositeMinimalParabolicLevi E t`. Every cocycle of
`C` on the cover `Spec E → Spec F` whose pullback at every real place of `F` is trivial has
trivial image in `G`. -/
theorem numberFieldTypeE6QuadraticLeviHasse :
    NumberFieldTypeE6QuadraticLeviHasseStatement.{u} :=
  numberFieldTypeE6QuadraticLeviHasse_of_centralProduct
    numberFieldTypeE6QuadraticLeviCentralProduct numberFieldOuterTypeAHasse

end Langlands.GroupScheme
