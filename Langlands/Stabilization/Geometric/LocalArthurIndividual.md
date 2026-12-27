# The supplementary row for a nonprincipal elliptic Levi datum

Arthur, *A stable trace formula I. General expansions*, §6, pp. 81–85,
(6.1)–(6.3), defines the quasi-split supplementary row by two equations.
For a local elliptic Levi datum, write $\delta'$ for a stable geometric
argument on the auxiliary Levi and $\delta$ for its transfer. In the
ordinary quasi-split case the equations read

$$
 I_M^{\mathcal E}(\delta',f)
   =\sum_{G'\in\mathcal E^0_{M'}(G)}
     \iota_{M'}(G,G')\widehat S^{G'}_{M'}(\delta',f')
       + S_M^G(M',\delta',f)
   = I_M(\delta,f).
$$

Here `Equations` uses the ordinary linear extension on transferred
arguments for the last expression. In particular `IE` includes the
supplementary term. The individual sum of `AmbientTransfers.individual`
in the coordinates of Mœglin–Waldspurger II.1.12 will instead give the
first term on the right. This distinction fixes the sign in (3.2′) of
Arthur, *A stable trace formula III. Proof of the main theorems*, §3.

## The central parameters

`ArthurIndividualData` takes elliptic representatives modulo the fixed
ambient centre, with the central ambient parameters excluded. Its other
data consist of matched transfers, auxiliary Levi placements, smaller
targets and lower stable rows. The size bounds refer to the derived
dimension before auxiliary extension. In the application the bound is
`t.dimSC`. The algebra of the equations only uses these lower rows and
their transfers.

For an ordinary global datum in matrix coordinates,
`nonprincipal_localize` shows that $s$ outside the absolute dual centre
remains outside it under restriction of Weil groups. The Weil coordinate
changes and the absolute centre stays the same. This observation does
not imply local ellipticity. The parameter comparison here uses an
elliptic localization in `AmbientTransfers`.

For a noncentral $s$ in the untwisted Levi, no $sz$ with $z$ in the
fixed Levi centre can become central in the ambient dual. Otherwise
commutation with the embedded Levi and faithfulness of the placement
give commutation of $s$ with the whole dual Levi. This proves
`proper_of_nonprincipal`. Thus the unrestricted elliptic coverage of
`A.E` and the proper coverage of `D` describe the same cosets.
`representatives` uses existence and uniqueness in both directions to
construct their unique matching bijection.

## Coefficients and auxiliary choices

`index_eq` compares the relative index against the full dual centre
with `Coefficient.barredCentreOrder`. Their defining subgroups intersect
the fixed endoscopic centre in the same group by
`Coefficient.Delta.center_inf_fixedH_le` and
`Coefficient.Delta.fixedG_le_center`. Hence the coefficient is the
barred order for the Levi divided by the barred order for the ambient
datum. `weight_eq` uses `endoscopicConjugacyLaws` to transport the
denominator across an equivalence of attached data.

For different presentations `Matched` requires equivalence of the
attached data and compatibility of the auxiliary transfers and lower
rows. It expresses the latter through maps of test quotients to a common
stable space. The two transfers agree there, and both rows are induced
by one linear row on that space. In applications with a character twist
from a change of auxiliary data, the twist is included in these maps.
Construction of those maps from auxiliary extensions is external to this
comparison. For the same choices `common` and `common_matched` supply
the entire matching using identity maps, given the smaller target bounds.

`properSum_eq` restricts the linear extensions used in the individual
sum back to stable geometric arguments, reindexes, and applies the two
termwise comparisons. `equations_individual` then verifies the defining
equations with the ordinary transferred integral and `individualDifference`.
Conversely `supplementary_eq` identifies any solution with this difference
on every stable geometric argument. These are identities for the specified
invariant input and lower stable rows. They require neither a comparison
of stabilized and invariant integrals at the current group nor a
regularity assumption on the argument.
