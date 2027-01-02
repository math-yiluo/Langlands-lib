# Opposite multiples in a paired trace identity

These are consequences of `HasKPPairedTrace` and its positive version.
Write $p,q$ for the reference distributions on the two sides and $U,L$
for the two support restrictions. The characters are $\chi_k,\psi_k$.
The sets $B,W$ index single failures on the first and second sides,
respectively, and $D$ indexes double failures.

## A single type with repetitions

`HasKPPositivePairedTrace.single_ray` assumes $p$ occurs among the
$\chi_k$, the first family has integral span on $U$, and all the
$\psi_k$ for $k\in W$ equal $\psi_j$ for one $j\in W$. Then $W$ is
finite and on $L$ the character $\psi_j$ equals $c q$ for a positive
rational $c$. The predicate `HasKPPositiveRationalRay` records this
proportionality together with detection of $q$ on $L$.

Indeed `rational_scalar` gives a positive rational multiplier for the
sum on $W$. A test supported in $L$ detecting $q$ thus detects every
term. Local finiteness on this one test makes $W$ finite. On all tests
supported in $L$, divide the sum identity by the positive cardinality
of $W$.

## A fixed class among the doubles

`HasKPPairedTrace.integral_in_class` uses the two mixed identities and
separation of the $\psi_k$. Fix $j\in W$ with $\psi_j$ detected by a test
supported in $L$. Take the doubles $k$ with $\psi_k=\psi_j$ and $\chi_k$
visible on $U$. Their $\chi_k$ are locally finite on **all** tests and
on tests supported in $U$ their sum is $-m p$, where $m>0$ counts the
members of $W$ with the fixed character. This gives `HasKPIntegralRelation`
for any set containing the retained $\chi_k$. The argument permits
repetitions throughout.

The detecting test proves finiteness of the class in $W$. In the reverse
mixed identity it also gives local finiteness on unrestricted tests at
the first place. Now fix a test $y$ supported in $U$. The forward mixed
identity gives local finiteness of the $\psi_k$ on the union of $W$ and
the doubles with $\chi_k(y)\ne 0$. Separate $\psi_j$ on this union.
With that selector the single sum is $m$, and the double sum is exactly
the sum over the retained class evaluated at $y$. The selector may depend
on $y$ while the class and the multiplicity remain fixed.
