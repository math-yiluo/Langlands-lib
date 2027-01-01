# Powers of an adjoint-unipotent element

Let $F$ be a nonarchimedean local field of residue characteristic $p$.
For $g$ in a compact subgroup with $\operatorname{Ad}(g)-1$ nilpotent,
`exists_residueChar_pow_mem_of_adjoint_unipotent` shows that every open
set containing the kernel of the adjoint representation contains
$g^{p^n}$ for some $n$.

For $j>0$ the identity
$$
j\binom{p^n}{j}=p^n\binom{p^n-1}{j-1}
$$
shows that $p^{\max(0,n-v_p(j))}$ divides the binomial coefficient, also
when that coefficient is zero. Its image in $F$ tends to zero for fixed
$j$ because the norm of every natural number is at most one and the powers
of $p$ tend to zero. This argument also works in positive characteristic.

For $A=1+N$ with $N$ nilpotent, apply a linear functional to the binomial
expansion of $A^{p^n}$. Nilpotence bounds the number of nonzero terms
independently of $n$. The constant term gives the value at the identity
and all remaining terms tend to zero.

Compactness provides a cluster point $a$ of the powers of $g$.
The scalar functions $y\mapsto\ell(\operatorname{Ad}(y)X)$ are continuous
by `RelativeBlock.continuous_adjoint_entry` applied to the identity
isomorphism. Each scalar sequence converges by the binomial calculation.
The image of $a$ is a cluster point of this sequence, so uniqueness of
limits in the Hausdorff field $F$ gives
$\ell(\operatorname{Ad}(a)X)=\ell(X)$ for every $X$ and every linear
functional $\ell$. The dual separates points, so $a$ is in the adjoint
kernel. The given open set is then a neighborhood of $a$, which suffices
for the existence of the required power.
