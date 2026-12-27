# Rescaling on the full rational root space

`GeometricRootRescalingStatement` gives the root-space calculation in
AGIKMS, proof of Lemma D.3.1, p. 187, from the geometric coordinates and
expansions. This version includes the asymmetric roots.

Take a nonarchimedean local field $F$ of characteristic zero, an algebraic
closure $K$, a finite Galois root set $R$ with $a$-data, and nonzero
coefficients $b_\alpha,c_\alpha\in K$ invariant under negation and
equivariant under Galois. Let $V$ be an $F$-space of dimension $|R|$ with
its module topology. Suppose the $F$-linear coordinates $P_\alpha:V\to K$
separate vectors and are equivariant. Suppose two quadratic forms satisfy
in $K$
$$
2 Q(v)=\sum_{\alpha\in R} c_\alpha P_\alpha(v)P_{-\alpha}(v),\qquad
2 q(v)=\sum_{\alpha\in R} c_\alpha b_\alpha P_\alpha(v)P_{-\alpha}(v).
$$
For any nontrivial unitary additive character $\psi$, the characters
$\psi\circ Q,\psi\circ q$ admit a `RootRescaling` presentation. Its sign
is the product over symmetric Galois orbits, taking $+1$ if $b_\alpha$
at the chosen representative is a root norm (`IsRootNorm`) and $-1$
otherwise. No splitting of $V$ or nondegeneracy of the forms is assumed.
The identification of these coordinates and forms in a Lie algebra remains
separate.
