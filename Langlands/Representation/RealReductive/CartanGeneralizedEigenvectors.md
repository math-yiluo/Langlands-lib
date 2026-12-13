# Joint generalized eigenspaces for a possibly singular Cartan parameter

A finite group $W$ acts on a commutative algebra $A$ over a field $k$.
`IsInvariantCartanEigenvector` requires that the invariant elements act on
$m$ through a character $\chi$ of $A$. The invariant radial equations give
this algebraic condition. The proof extends the eigenvector splitting
in `CartanInvariantEigenvectors` to the case where the orbit of $\chi$ may have repetitions.

Let $N=|W|$. For any $a$ vanishing on the orbit, form
$P(X)=\prod_w(X-wa)$. Its coefficients are invariant, and $P(a)=0$.
Acting on $m$, each coefficient can be replaced by its value under $\chi$.
The resulting polynomial is $X^N$, so $a^N m=0$.

To isolate each distinct orbit character $\psi$, choose $p_\psi$ taking the
value one at $\psi$ and zero at all the others. Such elements are products
of normalized differences obtained by separating pairs of characters. Set
$d=\sum_\psi p_\psi^N$. Since $1-d$ vanishes on the orbit, the truncated
geometric sum $t=\sum_{n<N}(1-d)^n$ satisfies $dtm=m$.

The joint components in
`exists_sum_joint_generalizedEigenvectors_of_invariant_eigen` are
$p_\psi^N t m$. For any $a$ in the kernel of $\psi$, the product
$a p_\psi$ vanishes on the orbit, so $a^N$ kills this component. This gives
a uniform exponent without a finite-dimensionality assumption on the module.
