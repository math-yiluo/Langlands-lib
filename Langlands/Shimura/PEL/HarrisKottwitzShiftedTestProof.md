# Recovering the integral data from the shifted Harris test

`CrystalPeriod.shiftedTest` proves `ShiftedTestStatement`. Let $\delta_s$
be the $s$-fold arithmetic twist of $\delta$. The test representative
belongs to the support of `T.phi` by `phi_mem_support_iff` with the
identity level element. Thus `phi_orders` gives the two matrix bounds on
the representative. `MatrixBounds.translate` gives the same bounds on
$\delta_s$ using the two supplied level factors.

`MatrixBounds.of_twist_iterate` removes one twist at a time.
By `frobenius_mem_testOrder`, a tensor is in the test order if its
coefficient Frobenius is. This applies both to the underlying tensor of
the point and to $p$ times the inverse since Frobenius fixes $p$.

For the counts, `MatrixBounds.position` gives a binary position of
$\delta_s$. In fact `BinaryPosition.count_of_test_coset` computes the
counts for any binary position of a point in the test double coset.
Fix a CM label $i$. Each level factor has determinant of norm one in
that matrix coordinate. Removing first the two diagonalizing factors
and then the two factors in the double coset expression shows that the
binary diagonal and the test representative have determinants of equal
norm. The former determinant is $p$ to the number of ones at $i$ by
`det_binary_diagonal`, and the latter is $p$ to `C.hodgeFunction i` by
`representative_det`. Since $0<\lVert p\rVert<1$, the exponents agree.
This computation needs no spherical base change datum.

Finally `MatrixBounds.reference_inclusions` uses the level equality in
`periodRightOrder_eq` to transfer the bounds on the original point to
right multiplications preserving the reference lattice $\Lambda$. Write
$F$ for coefficient Frobenius. For $x\in\Lambda$, `periodFrob_reference`
gives $F(x)\in\Lambda$, so $F(x)(p\delta^{-1})=p\Phi_\delta(x)$ belongs
to $\Lambda$. Also $x\delta\in\Lambda$. By `referenceFrob_surjective`
there exists $y\in\Lambda$ with $F(y)=x\delta$. Right multiplication
by $\delta^{-1}$ now gives $\Phi_\delta(y)=x$.
