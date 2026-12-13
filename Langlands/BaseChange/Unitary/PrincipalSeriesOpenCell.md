# Detecting quotients from the open cell

Write $P=MU$ for the Borel subgroup and $K$ for the Iwasawa level. For a representative $x\in K$ normalizing $M$, `HasCellNeighborhood` asks for an open subgroup $L$ with $x^{-1}L\subseteq P x^{-1}(U\cap K)$. `ContractsRadical` asks that every compact subset of $U$ can be conjugated into any prescribed open subgroup by an element of $M$.

`detectsQuotients_of_openCell` proves that the Jacquet weight indexed by the Weyl element of $x$ survives every nonzero quotient, under these two conditions and the hypotheses of the Bruhat support filtration. This is a deduction from support and compact averaging.

First cut the standard spherical vector down to $Px^{-1}L$. Any nonzero value is at a point $p x^{-1}u$ with $u\in U\cap K$, and the cut takes value one at $x^{-1}u$. It also takes value one at $x^{-1}$. Its Jacquet class has the desired character by `SupportedOnCell.weight`.

For an open $J\le K$ and compact subgroup $H$ of $U$, take $t\in M$ contracting $(U\cap K)\cup H$ into $xJx^{-1}$. Set $g=x^{-1}t$ and $m=x^{-1}tx$. Translate the cut by $g$ and divide by the inducing character with half modulus at $m$. Whenever the cut takes value one at $x^{-1}u$, the resulting section takes value one at $gug^{-1}$. Every nonzero value lies in the left $P$-orbit of such a point in $J$. On $J$ itself all nonzero values are one by triviality on $P\cap K$. This proves `ContractsToCuts`, so `ContractsToCuts.detectsQuotients` applies.
