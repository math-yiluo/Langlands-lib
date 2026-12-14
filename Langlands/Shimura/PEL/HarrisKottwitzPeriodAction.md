# Endomorphisms on the reduced period lattice

Use the basis, fixed field and coefficient intersection assumptions of `HarrisKottwitzPeriodMatrix`. Let $a$ be a Witt-linear endomorphism of the Dieudonné module $M$. Suppose an endomorphism $A$ of the descended dual space satisfies $A(x)(1\otimes v)=x(1\otimes a(v))$. By the integrality criterion `mem_fixedLattice_iff_extend`, precomposition by $a$ preserves the period lattice. Thus `actionMatrix` records the integral coordinates of $A$ on the descended basis.

The formula `actionMatrix_witt` identifies its Witt image with the transpose of the matrix of $a$. Indeed, evaluation on the $i$-th basis vector after pullback extracts the $j$-th coordinate of its image under $a$.

For functionals $f,g$ on $M/FM$ with $g([v])=f([a(v)])$, `actionMatrix_reduction` shows that the reduced matrix sends the boundary coordinates of $f$ to those of $g$. Expand the vector $a(b_i)$ in the Witt basis and use that scalars act on the quotient by their constant coefficients. This gives equivariance on the column space of the reduced period matrix whenever the pullback is defined on the quotient.
