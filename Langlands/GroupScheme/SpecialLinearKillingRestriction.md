# Nonvanishing on a special linear subalgebra

`KottwitzHilbert.specialLinear_killing_ne_zero` considers an injective
$K$-linear map $i$ from the trace-zero endomorphisms of an $E$-space of
finite dimension at least two into a finite-dimensional $K$-Lie algebra $A$.
It assumes $K$ has characteristic zero, $E/K$ is a field extension and
$i$ carries commutators to Lie brackets. It proves that the pullback of the
Killing form of $A$ is nonzero.

Use a basis to choose opposite off-diagonal matrix units $x,y$. Multiplying
matrix units gives $[[x,y],x]=2x$ with $x\ne 0$. The image $H$ of $i$ is
a Lie subalgebra, since commutators have trace zero. Thus the action of
$[i(x),i(y)]\in [H,H]$ on $A$ has the nonzero eigenvector $i(x)$ with
eigenvalue $2$. Its $n$-th power sends $i(x)$ to $2^n i(x)$.

If the pullback vanished, the trace form of $H$ acting on $A$ would vanish.
By `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero` the action of
$[H,H]$ would then be nilpotent. This contradicts the power calculation.
