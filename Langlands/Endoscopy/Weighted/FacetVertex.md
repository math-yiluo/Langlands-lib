# Prime-integral representatives of split vertices

`TameVertexStatement` isolates the prime-integrality argument of
Waldspurger, *Endoscopie et changement de caractéristique*, §1.1, p. 6
and §2.4, pp. 20–22, especially equations (1)–(6) in Lemma 2.4.1
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
It is formulated for the split arrangement of [FacetEndpoint](FacetEndpoint.md).
Working before descent allows the use of the prime tests for the full
absolute root datum, even when only a subset $R$ of its roots is used.

The forms `cuts R` are $r$ at `none` and $r-\alpha(v)$ at `some α`.
`TamePoint p` means that evaluation on every integral character has
rational denominator prime to $p$. The auxiliary denominator lemmas follow
from divisibility of the reduced denominator by any clearing denominator,
and from primality for sums, differences and products. The sum lemma uses
finite induction.

Suppose the wall grid is $e^{-1}\mathbb Z$ with $e>0$ prime to $p$, and
that the rank bound and `WaldspurgerGood` of [GoodPrime](GoodPrime.md)
hold. At any vertex modulo the common kernel of the cuts, the assertion
requires prime-integral depth and a prime-integral position giving exactly
the same value on each root in $R$. This permits changing a central
component that no cut detects.

Here is the linear algebra behind the formulation. Choose independent
roots spanning the active roots. If the depth cut is inactive, some active
root has coefficients on this basis whose sum differs from one. Otherwise
a direction taking value one on all the basis roots and increasing the
depth at unit speed fixes every active cut, contradicting `IsVertex`.
The affine relation test makes one minus this sum a unit at $p$. The
active cut values therefore determine a prime-integral depth. The
saturation test yields prime-integral coefficients for each integral
character in the rational span of the chosen roots, by evaluation on
all coroots. This gives prime-integral values on that saturated sublattice.
It is a direct summand, and changing the functional on a complement leaves
all cuts fixed by the vertex condition. This module states the vertex
assertion without proving it.
