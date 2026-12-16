# Rational objects of the quotient and geometric Frobenius

`QuotientTwistsStatement` formulates the quotient description of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1, pp. 136–137 and
138–140, for an action of a commutative group scheme $G$ on a scheme $X$.
Both are locally of finite type over the finite field $k$ and the geometric
stabilizers are quasi-compact. The rational objects are fppf sheaf torsors
over $k$ with equivariant map to $X$. The statement includes smoothness of
the discrete Galois module $G(\bar k)$ used to form continuous cohomology.

The assertion gives a choice of geometric section $s_A$ for each rational
object $A=(P,a)$ and an equivalence to `SchemeTwists`. Its functor sends
$A$ to $(a(s_A),p)$ with $p\sigma(s_A)=s_A$ for **geometric** Frobenius
$\sigma$. The arrow $f:A\to B$ is sent to the label $h$ with
$h f(s_A)=s_B$. For every section $x$ of $P$ over $\bar k$ the cocycle
given by $z_x(g)g(x)=x$ represents the same value at $A$ of an invariant
$H^1(k,G(\bar k))$ weight. This is continuous Galois cohomology of the
point module.

The origin of the statement is the combination of `TorsorDescentStatement`,
`TorsorRealizationStatement` and `SchemeCocycleStatement`. A twisted pair
has a unique continuous cocycle with the specified Frobenius value, and the
label equation at Frobenius then extends to all Galois elements. This gives
the arrow bijection, while realizing the cocycle and changing the chosen
section gives essential surjectivity. The cohomology class is unchanged by
that change of section. This module states the comparison without proving it.
