# Valuation centers under integral morphisms

Module `Langlands.Correspondence.Laumon.FiniteCoverValuationCenter`, namespace
`Langlands.Henniart.Laumon`.

`IsValuationCenter x v` says that the valuation ring in the function field of an
integral scheme dominates the stalk at `x`. Every stalk element has value at
most one, and its maximal ideal consists of the elements of value strictly
less than one.
`IsValuationCenter.of_isEquiv` transfers this property between equivalent
valuations.

`isValuationCenter_iff_on_affine` tests the center on any affine open containing
`x`. The stalk is the localization of the affine section ring at the prime of
`x`. Every eligible denominator has value one and is a unit in the stalk, so
localizing preserves both the value test and the maximal-ideal test.

`IsValuationCenter.image` uses the commutative square of the stalk and
function-field maps. The stalk map is local, so it pulls back the maximal ideal
of the source stalk to that of the target stalk.

`existsUnique_valuationCenter_over` applies to an integral morphism of integral
schemes that maps generic point to generic point. If the restriction of a
source function-field valuation is centered at `x`, the theorem gives a unique
center lying over `x`. Take an affine neighborhood `U` of `x` and its affine
preimage `V`. The sections on `V` are integral over the sections on `U`, hence
lie in the valuation ring. The pullback of its maximal ideal to the sections
on `V` gives a prime. Its contraction is the prime of `x` by the affine
center test. The affine spectrum identifies this prime with the unique center
in `V`.

This is the affine scheme argument underlying the identification of centers
in a finite cover with primes above the base prime. Its application to places
of curves agrees with the description by integral closure in Serre,
*Local Fields* (`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`),
II §3, Theorem 1 and Corollary 1, printed pp. 30–31.
