# Absolute discriminants near an involution

Let $F$ be a nonarchimedean local field of characteristic zero with a
complete nontrivial ultrametric norm. Write $|\cdot|_F$ for the residue
normalized absolute value. Let $V,W$ be finite-dimensional normed
$F$-spaces. For an endomorphism $C$, write $\det' C$ for `detModuloKernel`,
the determinant on the quotient of its space by $\ker C$.

`ExponentialDiscriminantStatement` gives neighborhoods of zero in
$\operatorname{End}(V)$ and of the identity in $\operatorname{End}(W)$.
For all $A,B$ in the respective neighborhoods, set $D=1-\exp(A)$ and
$M=1+B$. Then
$$
\ker D=\ker A,\qquad |\det' D|_F=|\det' A|_F,
$$
$M$ is injective, and
$$
|\det'(D\oplus M)|_F=|\det' A|_F\,|2|_F^{\dim_F W}.
$$
These equalities also apply when the determinants on the quotients vanish.

This is a local calculation for the fixed and moving summands of the
infinitesimal twist in `SignedSplittingStatement`. The exponential on the
fixed summand differs from the identity by a multiple of $A$ with a unit
determinant factor. On the moving summand local constancy of the absolute
determinant near $2\,\mathrm{id}$ retains the power of $|2|_F$, including
in residue characteristic two. Identifying the endomorphisms with the
blocks of a particular adjoint action is a separate step.
