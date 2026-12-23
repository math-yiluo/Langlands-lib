# The filtration of a positively graded polynomial law

`RankOne.GradedLawStatement` gives the algebraic input to
[FilteredPole](FilteredPole.md) for a radical graded by positive multiples
of one root. It is a derived lemma for the rank-one calculation in Arthur,
*The local behaviour of weighted orbital integrals*, §3, pp. 236–238,
(3.1)–(3.4). The resulting displacement uses the parameter $t=ψ(b)-1$
of the reduced wall used in [RankOneLimit](RankOneLimit.md) for the weights
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195.

Let $F$ be an infinite field. A `GradedLaw` on $F^n$ consists of positive
integer weights $w_j$, a polynomial law $p(x,y)$ with two-sided identity
zero, and a linear operator $L$. The dilations $D_z(x)_j=z^{w_j}x_j$
preserve $p$ and commute with $L$ for every $z\in F$. In exponential
coordinates on the earlier radical one expects $D_z$ from the inverse
central action and $L$ from the fixed part of the inverse adjoint action.
The lemma uses only these polynomial identities.

The polynomial matrix $A(t)$ acts as $D_{1+t}L$. Thus $B(t)=1-A(t)$
is invertible at some parameter, since $B(-1)=1$. There is a finite
descending filtration $W_0=F^n$, $W_m=0$ stable under every $B(t)$.
For $s,r\in W_i$ it satisfies

$$
 p(x+s,y+r)-p(x,y)\equiv s+r\pmod{W_{i+1}}.
$$

Consequently the displacement $Δ_t(x)=p(-A(t)x,x)$ has increment
$B(t)s$ modulo $W_{i+1}$ under translation by $s$, even at singular
parameters.

To see the origin of this filtration, take $W_i$ supported on coordinates
of weight strictly greater than $i$. Commutation with dilations over an
infinite field forbids entries of $L$ between distinct weights. In output
coordinate $j$, dilation equivariance forces each monomial of $p_j$ to
have weight $w_j$. The identities on the axes imply that every monomial
of $p_j-x_j-y_j$ uses both sets of variables. A term in the difference
of this remainder involving a shift of weight at least $i+1$ has weight
at least $i+2$. This gives the congruence and then its specialization to
$(-A(t)x,x)$.
