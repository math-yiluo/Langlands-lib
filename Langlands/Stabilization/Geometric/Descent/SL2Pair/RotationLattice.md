# Oriented bases for finite adelic lattices

This is the finite adelic step in calculating the support of the rational
sum of Arthur, *A stable trace formula II*, §1, (1.4), at the quarter
turn. `IntegralEntries` means that the entries of a finite adelic $SL_2$
matrix belong to $\widehat{\mathbb Z}$. Multiplication and inversion
preserve this property, the latter by the two-by-two adjugate formula.

For $X\in SL_2(\mathbb A_f)$ over $\mathbb Q$, `exists_oriented_basis`
uses `RationalLattice.exists_rat_mul_integral` from
[the rational lattice construction](../../../../Global/RationalAdelicLattice.md).
It supplies $X=BW$ with $B$ rational and both $W$ and $X^{-1}B$ integral.
Thus $d=\det B$ and its inverse are integral at every finite place, so
both are integers. As $d^2=1$, replacing $B$ by $A=B\operatorname{diag}(d,1)$
gives a determinant-one basis with $X^{-1}A$ still integral.

If $x\in SL_2(\mathbb Q)$ and $X^{-1}xX$ is integral,
`integral_rational_conjugate` applies this construction and conjugates
by $X^{-1}A$ to obtain $A^{-1}xA$ with integral entries at every finite
place. Its entries are therefore integers. If $x$ is also real $SL_2$
conjugate to the quarter turn, then so is $A^{-1}xA$.
`isConj_rotation_of_adelic` now applies the
[integral conjugacy criterion](RotationConjugacy.md) and transitivity
to obtain rational $SL_2$ conjugacy.
