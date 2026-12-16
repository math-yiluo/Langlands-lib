# Traces of compact subgroup characters and scalar commutators

`kpCompactCharacterTrace` proves `KPCompactCharacterTraceStatement`. Let
$G$ be a totally disconnected locally compact Hausdorff group with Borel
Haar measure $\mu$, and $H$ a compact open subgroup. Let $\varphi$ be a
Schwartz–Bruhat function equal to a character on $H$ and zero elsewhere.
`IsKPCharacterTest` expresses this by normalization at one, vanishing off
$H$, and left covariance under $H$. For an admissible complex representation
$\rho$, the space
$$
S=\{v\mid \varphi(g)\rho(g)v=v\text{ for every }g\in H\}
$$
is finite-dimensional, and the distribution character on $\varphi$ equals
$\mu(H)\dim S$.

Suppose conjugation $g\mapsto a^{-1}ga$ sends $H$ into itself and preserves
$\varphi$ there, and likewise for $b$. If $\rho(a)\rho(b)=z\rho(b)\rho(a)$
for a primitive $d$-th root of unity $z$, then $d$ divides $\dim S$.

## Proof

Left translation of the test shows that the range of the integrated
action lies in $S$. On each vector in $S$ its integrand equals the vector
times the indicator of $H$. The operator therefore acts on $S$ by the
finite positive scalar $\mu(H)$. Its range is all of $S$, which is
finite-dimensional by admissibility. Computing the finite-rank trace on
this space gives the formula.

The two conjugation identities ensure that $\rho(a)$ and $\rho(b)$
preserve $S$. Their restrictions are injective endomorphisms of a
finite-dimensional space, hence have nonzero determinant. Taking
determinants of the commutation relation and cancelling gives
$z^{\dim S}=1$, proving divisibility.

## Origin

This is an internal trace calculation for the use of compact subgroup
characters as auxiliary functions in metaplectic comparisons. It extends
the fixed-vector dimension calculation for subgroup indicators to an
inverse character space. The commutator argument accounts for a factor
in the multiplicity when normalizing elements have noncommuting lifts.
