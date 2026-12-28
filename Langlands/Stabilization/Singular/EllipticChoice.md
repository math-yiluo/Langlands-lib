# Elliptic maximal tori of connected reductive local groups

For a nonarchimedean local field $F$ with its valuation and topology, a
separable closure $K/F$ and any connected reductive $F$-group $I$,
`EllipticChoiceStatement` asserts the existence of a choice $a$ of maximal
torus with simply connected derived cover data as in
`AlgebraicFundamentalGroup.Choice`. Its preimage torus $U$ in that cover
satisfies

$$
 X_*(U_K)^{\operatorname{Gal}(K/F)}=0.
$$

This is the criterion `IsEllipticChoice`. It applies to the connected
reductive centralizer of a singular point without assuming that the
centralizer is quasi-split.

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), p. 379,
chooses an elliptic maximal torus of the connected centralizer over a
$p$-adic field. The discussion immediately before §9.2, p. 392, also invokes
existence for all connected reductive groups over $p$-adic fields. The form
here, including equal characteristic, is derived from the Library's elliptic
Weyl twist and the lifting and realization of normalizer cocycles. It extends
the scope of `LocalEllipticTorusStatement` to arbitrary connected reductive
local groups.
