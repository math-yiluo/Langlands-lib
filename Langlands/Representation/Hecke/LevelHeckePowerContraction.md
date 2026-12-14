# Bounding the prime divisors of sampling indices

`HasPowerContraction G` asks for a positive integer $r$ such that
$x^{r^n}$ converges to the identity for every $x$ in some neighborhood of
the identity. Restriction to a subgroup and passage to the image by a
continuous open homomorphism preserve this property, by the subspace
topology and continuity of the homomorphism.

Suppose $G$ is Hausdorff and totally disconnected. Inside any compact open
level $K$, open normal subgroups form a family shrinking to the identity,
by the open normal subgroup basis for profinite groups. Take one such
subgroup $H$ inside a neighborhood of contraction and let $m=[K:H]$.
Each $x\in K$ has $x^m\in H$. Consequently, for any open normal subgroup
$N$ of $K$, some $x^{mr^i}$ belongs to $N$. The order of the class of $x$
in $K/N$ therefore divides $(mr)^{i+1}$. By Mathlib's
`isPGroup_iff_card_dvd_pow` the order of the full finite quotient divides
a power of $mr$. This argument works for composite $mr$ as well.

All primes larger than $mr$ thus avoid all the indices in the family.
`MatrixSeparation.integral_eq_zero_of_contraction` uses this bound and the
comparison theorem in `LevelHeckeSampleIntegral` to deduce vanishing of the
Haar pairing from matrix separation, trace vanishing and the class power
lift property of the test, with no choice of sampling subgroups in its
hypotheses.
