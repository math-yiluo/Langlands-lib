# Consecutive nonzero degrees in a free exterior module

`Langlands.Algebra.exteriorAmplitude` proves
[`ExteriorAmplitudeStatement`](ExteriorAmplitude.md). Write $d=\dim_F V$.
The proof finds a single $m\in G(n)$ whose successive images under $d$
exterior generators witness that $G(n),G(n-1),\ldots,G(n-d)$ are all nonzero.

Choose the ordered basis `b` of $V$ given by `Module.finBasis F V`. In the
induced basis of the exterior algebra, let $t$ be the element indexed by the
full set of basis indices. As a basis element, $t$ is nonzero. It therefore
acts nontrivially on $M$, since a nonzero free module is faithful. If $t$
annihilated every $G(n)$, additivity and `Submodule.iSup_induction` would
show that it annihilates their sum, which is $M$. Thus there are $n$ and
$m\in G(n)$ with $t\cdot m\ne 0$. This argument only uses that the pieces
span, so they may overlap.

For this fixed $m$, the induction `chain` treats any ordered product of $k$
generators acting nontrivially on $m$. It proves that the image lies in
$G(n-k)$ and that every $G(n-j)$ with $0\le j\le k$ is nonzero. The empty
product acts as the identity, so $m$ itself witnesses the base case. For
$k+1$ factors, `ιMulti_succ_apply` writes the product as $\iota(v_0)q$,
where $q$ is the product of the remaining $k$ factors. Since
$\iota(v_0)\cdot(q\cdot m)\ne 0$, also $q\cdot m\ne 0$. Induction gives the
first $k+1$ nonzero pieces and places $q\cdot m$ in $G(n-k)$. Applying
$\iota(v_0)$ lowers the degree once more, giving a nonzero vector in
$G(n-(k+1))$.

Finally, `basis_apply_ofCard` identifies $t$ with a product of precisely $d$
generators. Applying `chain` to that product gives the claimed interval,
including the single piece $G(n)$ when $d=0$.
