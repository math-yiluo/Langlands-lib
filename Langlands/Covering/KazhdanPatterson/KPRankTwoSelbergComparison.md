# Spherical trace comparison with continuous lines

`KPRankTwoSelbergComparisonStatement` states an analytic input to the
rank-two polynomial trace comparison. Its model is Y. Z. Flicker,
*Automorphic forms on covering groups of GL(2)*, §§4.0–4.2, pp. 163–170,
especially §4.1 (2) and §4.2 Lemmas 1 and 2. The discrete difference is
compared with an intertwining contribution before isolating any spherical
character. The formulation here is internal. It specifies the spectral
shape, convergence and compatibility needed with the completion models and
matching tests of `KPRankTwoPolynomialTraceStatement`. It makes no claim that
Flicker's formula directly supplies these conditions. This file states the
comparison without constructing the trace formula.

## Finite and outside data

Take the even degree, twist-zero data of `KPRankTwoPolynomialTraceStatement`,
including a nonzero finite right-invariant quotient measure, a spherical
at infinity cuspidal realization $S$ trivial on the split centre with metic
finite components, and any attached system $t$. For each sufficiently large
finite set $V$ take the supplied irreducible admissible ordinary components,
compatible local splitting data and covering Haar measures. The conclusion
asks for ordinary Haar measures and genuine discrete subspaces $X_i$ of the
given quotient $L^2$. The comparison must hold for **any** family of
irreducible admissible local models isotypic in these subspaces at $V$.
The product traces $p_i(\tilde f)$ and $q(f)$ use these models and the
supplied ordinary ones respectively. Matching requires anti-genuineness and
the orbital integral identity wherever the power is regular semisimple.

At each outside place $w$, `KPRankTwoSelbergComparison` asks for a complex
algebra with a star operation and two elements $U_w,D_w$. On the characters
$\chi_{kw}$ for $k\in I\sqcup J$ and $\tau_w$ for the distinguished term,
they have eigenvalues the sum and product of a pair of nonzero complex
parameters. Their stars give the conjugate values. The sum of the squared
distances from the two distinguished eigenvalues is bounded by a common
$M_w>0$. These conditions only use the marked elements and do not require a
presentation of the algebra. The distinguished pair gives the Euler polynomial
of $t$ wherever defined outside $V$. Each auxiliary index $j\in J$ has the
Euler polynomials, almost everywhere, of a system attached to an isobaric
datum distinct from that of $S$.

For $i\in I$, `KPOutsidePrincipalEmbedding` requires compatible local cover
topology, the diagonal cocycle law and an inducing character whose two
power parameters have values $z_{iw,r}^{\operatorname{ord}(a)}$ at $a$.
An irreducible genuine smooth model isotypic in $X_i$ must embed in this
principal series. The principal series may still be reducible.

## Trace identity

There is a single choice of $a_i$ and $b\ne0$. Given matching tests, let
$c_i=a_i p_i(\tilde f)$ and choose signed auxiliary coefficients $c_j$.
For finite $T$ outside $V$ and tests $h_w$ put

$$
 A_k=c_k\prod_{w\in T}\chi_{kw}(h_w),\qquad
 B=b q(f)\prod_{w\in T}\tau_w(h_w).
$$

One fixed outside place $w_0$ admits a further test $g$, even when it
already lies in $T$. Suppressing the subscript $w_0$, the required identity is

$$
 \sum_k\chi_k(g) A_k-\tau(g)B
   = \sum_l\int_{\mathbb R}\rho_{ls}(g)d_l(s)\,ds.
$$

The coefficients $A_k$ and the terms $\chi_k(g)A_k$ are summable.
`KPIntertwiningLines` requires integrable densities with summable $L^1$
norms and convergence of the sum of integrals to the indicated difference.
The lines and densities may depend on the preceding tests and must work for
all $g$. On each line the values on $U,D$ are $a\cos(\lambda s+\theta)$
and a constant respectively, with $a\ne0$ and $\lambda\ne0$. The star and
squared distance conditions hold there as well. This reflects the two
opposite imaginary exponents on the unitary induction line. Taking a
polynomial in the scaled squared distance to the two target values is meant
to give a real spherical coordinate with null fibres on every line.
