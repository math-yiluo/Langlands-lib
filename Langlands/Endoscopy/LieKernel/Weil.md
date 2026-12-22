# Weil constants for the invariant pairing

`WeilStatement` concerns the constant `Kernel.gamma` in the [kernel comparisons](Comparison.md). For a characteristic-zero nonarchimedean local field $F$, a unitary nontrivial continuous additive character $\psi$ and the symmetric nondegenerate invariant form $B$ on $V=\mathfrak g(F)$, put

$$
q(x)=B(x,x)/2,\qquad f(x)=\psi(q(x)).
$$

The statement asserts that $f$ is a character of second degree with bicharacter $(x,y)\mapsto\psi(B(x,y))$. In particular, the self-dual measure `P.dx` uses the polarization of $q$. The factor $1/2$ makes sense also in residue characteristic two.

The Weil index $\gamma$ of $f$ has norm one and satisfies $\gamma^8=1$. There exists a compact open additive subgroup $M$ of $V$ such that for every compact open additive subgroup $L\supseteq M$,

$$
\int_L f(x)\,dX=\gamma,\qquad
I=\int_L f(x)\,dV\ne 0,\qquad I/|I|=\gamma .
$$

Here $dX$ is self-dual and $dV$ is any additive Haar measure. The same threshold works for all such measures. This is stabilization over compact opens, with no integrability claim on the whole space.

For an orthogonal basis $(v_i)_{i\in\mathrm{Fin}(n)}$, the statement gives the product of the one-dimensional indices of $t\mapsto\psi(B(v_i,v_i)t^2/2)$. It also gives equality of indices across two Lie algebras over $F$ whenever a linear equivalence identifies their phases pointwise, allowing different characters.

## Origin

J.-L. Waldspurger, *Le lemme fondamental implique le transfert*, `waldspurger-1997-le-lemme-fondamental-implique-le-transfert`, SHA-256 `a3f4cec3908ab9bb74c8f9c4988091700951568daf279c9f1549222406dbba21`, §1.1 p. 154 and §3.1 pp. 162–163, supplies the normalization and use of the Weil constant. The uniform subgroup formulation and the comparison by identifying phases specialize the [Weil index of a second-degree character](../../Theta/WeilIndex/Defs.md). The eighth power and diagonal formula use the quadratic case treated in the [one-dimensional theory](../../Theta/WeilIndex/OneDimensional.md). The statement here permits a common arbitrary universe for the field and Lie algebra.
