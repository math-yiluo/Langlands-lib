# Local transfer at small base discriminants

`SimpleBaseTransferStatement` states the local unweighted input for the
base terms of Halleck-Dubé, Lemmas 16.20–16.22, pp. 158–160. In particular
it asks for both parts of the argument around (16.4.2), namely transfer
and nonvanishing. This file states the proposition without proving it.

Let $K$ be a nonarchimedean local field of prime characteristic $p$ with
residue cardinality $q$ and finite unramified quotient $\Delta$. Use a
root induction $E$ on a finite group $\Gamma$, with endoscopic Levi roots
$S$ and original Levi roots $M$. Assume that $p$ divides none of the
orders of the ambient Weyl group, $\Gamma$ and $\Delta$. Take the
invariant chamber condition `E.HasChamber`, an invariant frame for the
original action, and any homomorphism $f:\Delta\to\Gamma$. Both local
actions use this homomorphism. In particular the restrictions need not
remain elliptic.

Take a normalized local Lie family $U$ on the original side and a
normalized realization $Y$ of an induced datum at the node $S$ on the
restricted endoscopic side. For any integral regular endoscopic
parameter $b$ and toral representative $Z$ over the separable closure,
suppose the products of root values on $S$ and $M$ have orders $n$ and
$n+2r$ for natural numbers $n,r$ satisfying $n+r\leq 1$. The order of
a ground field uniformizer is one. The conclusion is `E.CountTransfer`
with exponent $r$.

In detail, the stable count on the induced side must be nonzero, and
the count on the original side, at the projection of $b$ with the
inverse-parameter character of `E.local_character`, must be $q^r$ times
the stable count. `BaseLeviCount` uses integral double cosets with the
index of the compact stabilizer inside the largest compact subgroup of
the centralizer. The coefficients of the stable sum are one. Both sides
use standard measures. The factor $q^r$ compensates for the two square
root discriminants as proved in `BaseCountTransfer`.

The orders $(1,1)$ on $S,M$ correspond to the simple discriminant of
Lemma 16.20 and $(0,2)$ to the simple resultant of Lemma 16.21. The
unit case $(0,0)$ includes the base comparison of Lemma 16.22 and the
case disjoint from the discriminant. The formulation isolates the two
base products. It imposes no order bound on roots outside $M$ and
makes no assertion about the weighted terms on larger Levis.
