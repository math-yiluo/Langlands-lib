import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesKernelReduction
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesSurjectivityProof
import Langlands.GroupScheme.Rational.NumberFieldAbsolutelyAlmostSimpleHasseKernelProof

/-! # First cohomology of simply connected groups over number fields and real places

For a semisimple simply connected group `G` over a number field `F`, the localization map
`H¹(F, G) → ∏_{w real} H¹(F_w, G)` is bijective (Milne, *Algebraic Groups* (2017),
Theorem 25.65, printed p. 563; Platonov–Rapinchuk, *Algebraic Groups and Number Theory*
(1994), Theorem 6.6, printed p. 286). This module proves
`SimplyConnectedRealPlacesCohomologyStatement` by assembling its two clauses from the
Library:

* injectivity is `simplyConnectedRealPlacesInjectivity_of_galoisHasseKernel` applied to the
  finite-Galois Hasse kernel `numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
  numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel`;
* surjectivity is `simplyConnectedRealPlacesSurjectivity`. -/

universe u

namespace Langlands.GroupScheme

/-- Injectivity of localization at the real places for simply connected groups over number
fields: two cocycles on a finite separable field cover that are cohomologous at every real
place are cohomologous. -/
theorem simplyConnectedRealPlacesInjectivity :
    SimplyConnectedRealPlacesInjectivityStatement.{u} :=
  simplyConnectedRealPlacesInjectivity_of_galoisHasseKernel
    (numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
      numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel)

/-- Milne 2017, Theorem 25.65: for a semisimple simply connected group over a number field,
localization at the real places is bijective on first cohomology, in the cocycle encoding of
`SimplyConnectedRealPlacesCohomologyStatement`. -/
theorem simplyConnectedRealPlacesCohomology :
    SimplyConnectedRealPlacesCohomologyStatement.{u} :=
  fun F _ _ G hG =>
    ⟨fun L _ _ _ _ ξ₁ ξ₂ h => simplyConnectedRealPlacesInjectivity F G hG L ξ₁ ξ₂ h,
      fun L _ _ _ _ c => simplyConnectedRealPlacesSurjectivity F G hG L c⟩

end Langlands.GroupScheme
