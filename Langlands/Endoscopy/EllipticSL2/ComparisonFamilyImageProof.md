# Joint image of genuine and auxiliary transfers for elliptic SL₂

`comparisonFamilyImage` proves `ComparisonFamilyImageStatement` by combining
the fixed-test comparison in [CharacterOrbits](CharacterOrbits.md) with the
simultaneous image theorem in [TraceCharacterImage](TraceCharacterImage.md).
The argument applies to arbitrary indexed families, including repeated
presentations of a torus. The genuine function $\phi_i$ and the auxiliary
functions $A_{i,\rho}$ are prescribed independently at each index.

## Extracting the coefficients

Suppose that one group test $f$ has the required regular stable integrals of
$f_0$ and satisfies all the matching equations. Write $g_i$ for its normalized
ordinary transfer, `realTransfer` or `padicTransfer`, with the given measures,
additive character and pinning at $i$. Set

$$
c_i(\theta)=\int_{T_i} g_i(z)\theta(z)\,dt_i(z).
$$

At each index we need one non-norm representative and one compatible system
of orbital measures to apply the matching hypothesis. Over the reals,
`RealSheets.neg_one_not_norm` gives the representative $-1$ and
`exists_realTransfer` supplies the measures. Over a p-adic field,
`exists_padicTransfer` supplies both. The forward implication of
`realTransfersComparisonFamily_iff` or `padicTransfersComparisonFamily_iff`
then gives `HasCharacterIntegrals` for $\phi_i$ and all $A_{i,\rho}$ with
these coefficients.

The same $f$ witnesses the ordinary image condition for the whole family.
By `exists_realTransfers_coefficients_iff` or
`exists_padicTransfers_coefficients_iff`, the coefficients satisfy generator
compatibility after normalization by the pinning sign and lambda factor.
At every index they have rapid decay in the real case and finite support in
the p-adic case.

For uniqueness, `HasCharacterIntegrals.unique` equips the root cover with its
Borel measurable space. For each $\theta$, any two proposed values are equal
to the integral of the same $\phi_i$ against the same genuine character for
`rootCoverMeasure` induced by $dt_i$. Function extensionality first in
$\theta$ and then in $i$ gives equality of coefficient families.

## Recovering simultaneous matching

Conversely, take the common coefficients satisfying the stated conditions.
The reverse implication of the ordinary image theorem gives **one** $f$
with the prescribed regular stable integrals and with character integrals
of $g_i$ equal to $c_i$ for every $i$. Now fix any index, any non-norm
representative and any compatible system of measures. Substituting the
coefficient equality into the fixed-test comparison gives all the matching
equations from `HasCharacterIntegrals`, using the continuity of the prescribed
functions. The choice of $f$ precedes these choices of representatives and
measures. Uniqueness is asserted only for the coefficients.
