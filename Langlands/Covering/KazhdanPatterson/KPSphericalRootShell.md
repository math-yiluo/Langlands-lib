# Cancellation of outer shells

`RootShellLaw` describes a scalar function $\phi$ with values $A$ on the maximal
ideal and $B$ on the units. For $d$ of order $n>0$, the law on negative orders
is $\phi(x)=q^{-n} X\phi(dx)$ when $dx$ has nonpositive order, and $\phi(x)=0$
when $dx$ has positive order. Here $q$ is the residue cardinality.

Suppose $\phi$ is integrable on each order ball. Write $V$ for `integerVolume`,
the additive Haar volume of the valuation ring in complex scalars, and $L(l)$
for the integral of $\phi$ over the ball of order at least $-l$. The lemma
`RootShellLaw.ballDifference_eq` proves, for $l\ge 0$,

$$L(l+n)-X L(l)=V\big(q^{-1}(1-X)A+(1-q^{-1})B\big).$$

The formula is a finite version of geometric shell summation. The pointwise
law identifies the function outside the valuation ring, extended by zero,
with the dilation by $d$ of its restriction to the complement of the maximal
ideal, multiplied by $q^{-n}X$. The ball scaling formula cancels $q^{-n}$.
The two remaining integrals over the maximal ideal and the units follow from
scaling the constant function by a uniformizer and taking a difference of
balls. This derivation uses no convergence hypothesis on $X$.
