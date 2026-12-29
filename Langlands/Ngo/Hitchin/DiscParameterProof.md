# The class of a cocharacter evaluated on a point parameter

`Langlands.Ngo.Hitchin.discParameter` proves
[`DiscParameterStatement`](DiscParameter.md). The first conclusion follows
from [`Disc.exists_parameter`](DiscParameterDegree.md), which constructs a
loop from a single equation of the chosen point on the full cover of the
disc. For the second conclusion fix any parameter $u$ and use
[`discLoopClass`](DiscLoopClassProof.md). Write $C_J$ for the resulting
loop class map for $J$, with values written additively.

Suppose $P$ has transition $x$ and the changed loop satisfies
$j(x)=q(c_n(u))a$, where $c_n$ is `U.column b n` and $a$ is integral.
The property `computes` gives $[P]=C_G(x)$. Naturality, additivity and
the vanishing of the class of an integral section give
$$
  j_*[P] = C_H(j(x)) = C_H(q(c_n(u))) = q_* (c_n)_* C_J(u).
$$
The last step uses naturality for the composite and `picardComponentsMap_comp`.

Let $m$ be `E.modificationDegree p` and $L$ the lattice degree on $B$
formed from $m$ and the basis $b$. By
[`PowerCoordinates.latticeDegree_column`](InducedRelations.md) and
[`Disc.parameter_degree`](DiscParameterDegree.md),
$$
  L\big((c_n)_* C_J(u)\big)=m(C_J(u))\,n=1\cdot n=n.
$$
Injectivity of $L$ identifies this component of $B$ with $L^{-1}(n)$,
giving $j_*[P]=q_* L^{-1}(n)$. The factorization of $j(x)$ is a hypothesis.
No injectivity or surjectivity of $j$ or $q$ is needed.
