# Real parabolic coordinates on a regular centralizer quotient

Let $G=\mathrm{GL}_n(\mathbb R)$, let $M$ be the Levi subgroup for a block
shape with unipotent radical $U$, and write $K=\mathrm O(n)$. For $d\in M$
regular semisimple in $G$, put $A=Z_M(d)$ and $H=Z_G(d)$.
`realParabolicOrbitChart` is the continuous map

$$ ((A\backslash M)\times U)\times K \longrightarrow H\backslash G,
\qquad ((Am,u),k)\longmapsto Hmuk. $$

It specializes `parabolicOrbitalQuotientMap` from ordinary parabolic descent,
with the factors grouped so the compact integral can be evaluated last.

`measure_realParabolicOrbitChart` shows that any nonzero regular right
invariant measure on the target equals a positive finite scalar times the
pushforward of the product of any such measure on $A\backslash M$ with Haar
measures on $U$ and $K$. Thus the same scalar works for every orbital
integrand on this quotient.

The proof starts with two-sided Haar measures on $M$ and $G$. Regularity of
$d$ identifies the two centralizers and makes them commutative. Transporting
a Haar measure across that identification gives compatible choices on the
two subgroups. For the corresponding quotient measures, the claim follows
from the real parabolic Haar formula and `quotientMeasure_eq_smul_map_product`.
Uniqueness up to positive scalar for nonzero regular invariant quotient
measures then accounts for the two prescribed normalizations.
