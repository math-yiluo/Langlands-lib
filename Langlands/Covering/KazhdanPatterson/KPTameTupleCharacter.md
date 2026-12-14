# Prescribing a tame genuine inducing character on powers

This module constructs the local inducing datum needed to match a tuple of
unramified linear characters with the tame Kazhdan–Patterson principal series.
It uses the tame subgroup and the normalized splitting conventions of
`KPUnramifiedPrincipalSeriesStatement` and the extension argument of
`KPTameCanonicalExtension`.

For characters $\chi_i$ of $F^\times$, `kpTupleCharacter` sends a diagonal
tuple $t$ to $\prod_i \chi_i(t_i)$. The map `kpCoefficientPowerSection`
sends $(a,t)$ to the product of the coefficient $a$ and the distinguished
section at $\operatorname{diag}(t^n)$ in the centre of the covered torus.

`exists_kpTameTupleCharacter` assumes a normalized integral splitting, the
tame Hilbert symbol or its inverse, and $\gcd(n,r(1+2c)-1)=1$. For any
faithful coefficient character and any tuple trivial on integral units, it
constructs a genuine continuous inducing character on the canonical tame
subgroup. Its restriction to the lifted integral subgroup is trivial and its
central character on the power section is `kpTupleCharacter`.

The coprimality assumption makes the scalar exponent of the tame diagonal
subgroup equal to $n$. Thus every projected element has coordinates $t^n u$
for an integral unit tuple $u$. Dividing out the two sections leaves an
element of the coefficient group. Conversely, when the image of $(a,t)$ is
in the integral lift, $t^n$ and hence $t$ are unit tuples. The section at
$t^n$ already belongs to that lift, so the injectivity of projection there
forces $a=1$. The product of the prescribed characters therefore satisfies
the compatibility hypothesis of `exists_unique_extension_of_central_mul`.
The resulting character has open kernel since it is trivial on the
intersection with the integral lift.

Finally `KPPrincipalSeriesCharacter.root_eq_tuple_ratio` evaluates this
prescription on each coroot with distinct indices. The two nontrivial
coordinates give $\chi_i/\chi_j$, with all other factors equal to one.
This calculation uses only the power prescription.
