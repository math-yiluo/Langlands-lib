# Preserving a finite eigenvalue pattern by roots of unity

`exists_rootOfUnity_pattern` replaces a family of nonzero complex numbers $\lambda_i$ indexed by $\operatorname{Fin}(n)$ by complex numbers $\nu_i$ with a common positive exponent $m$ such that $\nu_i^m=1$. The replacement satisfies

$$ \lambda_i=\lambda_j\iff \nu_i=\nu_j,\qquad
   \lambda_i\lambda_l=\lambda_j\lambda_k\implies \nu_i\nu_l=\nu_j\nu_k. $$

The second condition preserves equalities between eigenvalue ratios. This linear algebra argument is used for passage from a semisimple matrix to a finite-order matrix in the endoscopic kernel calculation.

## A rational linear functional

Set $u=2\pi i$. For a $\mathbb Q$-linear functional $f:\mathbb C\to\mathbb Q$ with $f(u)=1$ put

$$ P_f(z)=\exp(f(z)u). $$

This is multiplicative under addition. Equal exponentials of two arguments imply equal $P_f$ values, since their difference is an integral multiple of $u$. Also $P_f(z)=1$ precisely when $f(z)$ is integral.

The key step `separate` chooses $f$ so that $P_f(z)\ne 1$ for every member $z$ of a prescribed finite set with $\exp z\ne1$. Begin with any functional taking $u$ to one, which exists by linear duality. Proceed by finite induction. If a new $z$ requires separation and $P_f(z)=1$, then $z-f(z)u\ne 0$ since $f(z)$ is integral. Choose a rational linear functional $l$ taking that nonzero difference to one. Then

$$ g=l-l(u)f\qquad\text{satisfies}\qquad g(u)=0,\quad g(z)=1. $$

Replace $f$ by $f_j=f+g/(j+1)$ for a sufficiently large positive integer $j$. This keeps the period value and makes $f_j(z)$ nonintegral. For each earlier argument $w$, continuity of the exponential gives $P_{f_j}(w)\to P_f(w)$. Finitely many previously established inequalities thus hold simultaneously for large $j$. This convergence uses only the sequence of scalars at each fixed argument.

## Applying the functional

Take $x_i=\log\lambda_i$ and apply the construction to all $x_i-x_j$. Set $\nu_i=P_f(x_i)$. Separation gives the reverse implication in the equality condition. The forward implication and the product condition follow from preservation of equal exponentials, applied respectively to single logarithms and to sums of two logarithms. Each $\nu_i$ raised to the denominator of $f(x_i)$ is one. The product of the denominators is a common positive exponent, with empty product one.
