# Good reduction of semisimple centralizers and integral transport

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §7, Proposition 7.1, pp. 385–387, considers an integral semisimple element $g$ in a reductive model $M$ over the valuation ring of a characteristic-zero nonarchimedean local field $F$. Put $K=M(\mathcal O_F)$ and $I=G_g^\circ$.

`IsGoodIntegralPoint` requires integrality, semisimplicity and a closed split torus over the separable closure containing the geometric point. Each root on this torus has value $1$ at the point or differs from $1$ by an element of norm one. One may use a split maximal torus. Allowing any such split torus suffices for the adjoint weight calculation.

`GoodReductionStatement` asserts existence of a closed connected reductive representative for $I$. For every such representative it gives a reductive model with closed inclusion in $M$. Its integral points and unramified units are the inverse images of those for $M$.

For $x\in G(F^{\rm sep})$ such that $x^{-1}gx\in K$, it also asserts
$$
(\forall\sigma,\ \sigma(x)x^{-1}\in I(F^{\rm sep}))
\quad\Longleftrightarrow\quad x\in I(F^{\rm sep})K.
$$
This formulation retains the condition on the connected centralizer in the presence of components. It is an intermediate result for the stable conjugacy and cohomology assertions of Proposition 7.1. The criterion comes from integral transport for the inner automorphism of the prime-to-residue-characteristic Jordan part. The root hypothesis ensures that this substitution preserves the neutral centralizer.
