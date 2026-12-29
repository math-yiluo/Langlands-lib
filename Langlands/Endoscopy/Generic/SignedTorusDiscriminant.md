# Discriminant conversion on the signed exponential chart

Use the finite normed extension $E/F$, signed twist $\theta$, skew Lie
algebra coordinates $i:T\to M_{n+1}(E)$, commutators $d_x$ and opposite
shift $i(z)$ of [SignedRegularRank](SignedRegularRank.md). In particular
$F$ is a nonarchimedean local field of characteristic zero and both
normed fields are complete and ultrametric. For the moving triangular
spaces of [SignedSplitting](SignedSplitting.md), put

$$k=\dim_F Y-\dim_F X,\qquad \tau=|2|_F^k,$$

using the modulus of multiplication by two on $F$.

`SignedTorusDiscriminantStatement` gives one open neighborhood $U$ of zero
in $T$. Suppose $t\in F^\times$, $t^2x\in U$ and $i(x)$ has separable
characteristic polynomial. Let $y,p\in\mathrm{GL}_{n+1}(E)$ be such that
$p^{-1}y\theta(p)$ is fixed by $\theta$ and equals $\exp(i(t^2x))$.
For the signed tangent action $A$ at $y$,

$$\dim_F\ker(1-A^2)-\dim_F\ker(1-A)=k.$$

If $L$ gives coordinates for $A-1$ modulo $\ker(1-A^2)$ as in
[FullTorusDiscriminant](FullTorusDiscriminant.md), then
`twistedDiscriminantFactor` is positive and its complex value is
$\sqrt{\tau}\, L.\mathrm{root}$, with $L.\mathrm{root}\ne0$.

This is a local matrix calculation. The constancy of the exponent comes
from [SignedTorusRank](SignedTorusRank.md), [SignedRegularRank](SignedRegularRank.md)
and [SignedTorusDimension](SignedTorusDimension.md). The quotient coordinates
are an input.
