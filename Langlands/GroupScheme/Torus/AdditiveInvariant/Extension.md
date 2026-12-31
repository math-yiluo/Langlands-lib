# Extending an invariant from lattices to modules

This module supplies the presentation argument for `TorusAdditiveInvariantStatement`.
For a ring $R$, an $R$-lattice here means a left $R$-module whose underlying
abelian group is finite free over $\mathbb Z$. We allow noncommutative rings
so that we can take $R$ to be an integral group ring.

`Value R V` assigns an element of the additive group $V$ to each module in
the given universe. `Additive` requires additivity on short exact sequences
whose middle term is finitely generated over $\mathbb Z$. `LatticeAdditive`
also requires the middle term and quotient in the test sequence to be free
over $\mathbb Z$. In this case the submodule is a lattice too, by `finite_sub`
and `free_sub`. Both additivity conditions imply invariance under isomorphism
on their respective domains by considering sequences ending in a zero module.

Suppose $R$ is itself finite free over $\mathbb Z$ and $a$ is lattice additive.
For a finitely generated $R$-module $M$, `extend` chooses a surjection from a
finite free $R$-module and takes the difference between its value and that of
the kernel. It gives the unused value zero outside the finitely generated case.
`LatticeAdditive.extend_eq` allows any surjection $p:A\twoheadrightarrow M$
from a lattice in this formula,

$$
\widetilde a(M)=a(A)-a(\ker p).
$$

Indeed, for another such surjection $q:B\twoheadrightarrow M$,
`LatticeAdditive.compare` forms the kernel of $(x,y)\mapsto p(x)-q(y)$ in
$A\times B$. This lattice projects onto $B$ with kernel identified with
$\ker p$, and onto $A$ with kernel identified with $\ker q$. Equating the two
expressions for its value proves independence. When $M$ itself is a lattice,
additivity in the presenting sequence gives `LatticeAdditive.agrees`.

Finally take a short exact sequence $A\xrightarrow{i}B\xrightarrow{p}C$ with
$B$ finitely generated over $\mathbb Z$. Choose a surjection $q:P\to B$ from
a finite free $R$-module and put $K=\ker(pq)$. Exactness and injectivity of
$i$ give a surjection $f:K\to A$ characterized by $i f=q|_K$. Its kernel
maps isomorphically to $\ker q$. Applying the difference formula to $f$, $q$
and $pq$ cancels $a(K)$ and proves `LatticeAdditive.additive`.
