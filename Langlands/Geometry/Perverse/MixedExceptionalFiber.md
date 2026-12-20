# Finite exceptional fibres for mixedness

Let $k$ be finite, $\ell$ a prime invertible in $k$ and
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ an embedding. For a
bounded constructible Weil complex $K$ on a locally finite type
$k$-scheme $X$, `mixedExceptional` is the set $E(K)$ of points with no
Zariski open neighbourhood on which $K$ is $\iota$-mixed.

`MixedExceptionalFiberStatement` assumes that $X$ is separated of finite
type. It asserts that $E(K)$ is closed and that $E(K)=\varnothing$ if
and only if $K$ is mixed. Let $f:X\to Y$ be proper with $Y$ separated
of finite type over $k$. Suppose $Rf_!K$ is mixed near $y\in Y$ and
$E(K)\cap f^{-1}(y)$ is a finite set. Then $K$ is mixed on $f^{-1}(V)$
for some open neighbourhood $V$ of $y$.

In particular, if $K$ is mixed and $Y$ is integral with generic point
$\eta$, then
$$
E(D_X K)\cap f^{-1}(\eta)\text{ finite}
\quad\Longrightarrow\quad \eta\notin f(E(D_X K)).
$$
Finiteness here concerns points of the underlying topological spaces.
No generic finiteness of $f$ itself is needed.

This refines the use of a relatively finite exceptional set in Deligne,
*La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §6.1.8,
pp. 244–245, after triangle (2). The fibrewise formulation uses that a
proper morphism with finite fibre is finite over a neighbourhood of
that fibre's base point, together with base change and generic duality.
