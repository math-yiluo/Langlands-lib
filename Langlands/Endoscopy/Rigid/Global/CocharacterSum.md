# The sum obstruction for local cocharacters

These maps implement the bottom row of Kaletha, *Global rigid inner
forms*, §3.7, Corollary 3.7.4, p. 47. The construction works for an
arbitrary `PlaceSystem` $P$ and `CocharacterData` $C$. For the arithmetic
row use `absoluteSystem` and take the larger and inner coefficient groups
to be $\bar Y$ and $Y$ respectively.

`fullAugmentation` is the span in $\bar Y$ of $\sigma y-y$ for
$y\in Y$ and $\sigma$ in the acting group. It contains the analogous
submodule for every stabilizer. Consequently the identity on $\bar Y$
induces `toFull` from each local quotient to $\bar Y/IY$. `Obstruction`
is the torsion subgroup of the latter.

`PlaceSystem.LocalFamily` is the direct sum of the torsion groups at
the chosen positions. `localizations` takes a global torsion class to
its family of orbit sums. A representative has finite support and only
base places below that support can contribute. `sumMap` adds the
projections of this family to `Obstruction`. `sumMap_eq` computes the
underlying quotient class by summing over any finite set containing the
support.

## Vanishing on global classes

`sumMap_localizations` exchanges the finite sum over the base places
with the sum over positions in the representative. A position contributes
only at its own base place. At a chosen position the transporter is the
identity. Elsewhere the coefficient is in the inner group, so any
translation leaves its image modulo $IY$ unchanged. Each contribution
therefore equals the original coefficient modulo $IY$. The total is zero
by the degree condition. This proves the vanishing of the composite in
Corollary 3.7.4. Exactness also requires the converse lifting assertion.
