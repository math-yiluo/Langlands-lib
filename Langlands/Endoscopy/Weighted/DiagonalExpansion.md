# Formal expansion on a diagonal chart

Consider the chart over $K$ with $z_i^n=a_i+b_i t^n$, where all $a_i$
are nonzero, $n>0$ and $n$ is invertible in $K$. Let $o$ be a
$K$-point over $t=0$. The map `expansion` is a $K$-algebra homomorphism
from the coordinate ring to $K[[X]]$ sending $t$ to $X$ and reducing
to $o$ on taking constant coefficients.

For each coordinate, $o(z_i)$ is a nonzero root of $Z^n-a_i$.
The polynomial $Z^n-(a_i+b_i X^n)$ has unit derivative at this
constant lift. Completeness at $(X)$ and Hensel's lemma give a root
with the required constant term. The presentation of the chart then
gives the homomorphism.

The uniqueness result `expansion_ext` applies also to ring maps that
act semilinearly on constants. Suppose two maps agree on $K$ and $t$,
the common image of $t$ has zero constant term, and the two constant
term maps agree. For each $i$ the images $u,v$ of $z_i$ have the same
$n$th power and the same nonzero constant term $c$. The geometric sum
multiplying $u-v$ in $u^n-v^n$ has constant term $nc^{n-1}\ne 0$.
Thus $u=v$ by cancellation, proving equality on all the generators.
