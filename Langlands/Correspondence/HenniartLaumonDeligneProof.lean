import Langlands.Correspondence.HenniartLaumonNumericalProof

/-!
# The Laumon–Deligne count over p-adic fields

Proof of `LaumonDeligneCountStatement`, which combines the equal-characteristic rank shift of
Henniart (1988), §4.3, with the close-fields comparison of §5.1 (Deligne (1984), §3.5), as in
Proposition `prop:LD` of the route note `operator-numerical-llc-route-2026-11-16`: the
implication `laumonDeligneCount_of_ladicTwistBijection` of
`Langlands.Correspondence.HenniartLaumonDeligneFromFourier` applied to
`laumonLadicTwistBijection` (module `Langlands.Correspondence.HenniartLadicTwistBijectionProof`).
-/

universe u v

namespace Langlands.Henniart

/-- **The Laumon–Deligne count** (the equal-characteristic rank shift of Henniart (1988), §4.3,
combined with the close-fields comparison of §5.1): for a p-adic field `K` with absolute
ramification index `e` and `1 ≤ s < (k + 1) e`, the extended counts `T_K(k + 1, s)` and
`T_K(k + s + 1, s)` of irreducible Weil orbits of torsion number one at Swan exponent `s` agree
(`LaumonDeligneCountStatement`); from `laumonDeligneCount_of_ladicTwistBijection` and
`laumonLadicTwistBijection`. -/
theorem laumonDeligneCount : LaumonDeligneCountStatement.{u, v} :=
  laumonDeligneCount_of_ladicTwistBijection laumonLadicTwistBijection

end Langlands.Henniart
