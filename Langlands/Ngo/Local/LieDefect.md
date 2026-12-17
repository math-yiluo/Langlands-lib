# Invariant Lie tensors and the discriminant order

The numerical comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.7.5, p. 47, uses the dimension described in Corollary 3.8.3, p. 49.
`LieDefectIndexStatement` isolates the comparison for that vector space.

Let $R=K[[t]]$. Write $A$ for the algebra of the pulled-back cameral cover,
$B$ for its integral closure in the generic fibre and $V$ for the dual of
$K\otimes_{\mathbb Z}X$. For $A$ finite over $R$, `normalizationQuotient`
is $B/\operatorname{im}(A\to B)$. The action on functions descends to this
quotient. The diagonal action uses the contragredient action on $V$.
`lieDefect` is the module
\[
  ((B/\operatorname{im} A)\otimes_K V)^W.
\]
`lieDefectDimension` takes its $K$-dimension using `Module.finrank`.

`liePullback` is the induced map from $(A\otimes_K V)^W$ to
$(B\otimes_K V)^W$. For finite $W$ of order invertible in $K$,
`lieDefectEquiv` identifies its cokernel over $R$ with `lieDefect`.
The proof uses equivariance of the normalization map and applies
`fixedTensorQuotientEquiv` after mapping the order unit to $R$.

For a finite reduced based root datum over an algebraically closed field in
`GoodCharacteristic` and an arc with nonzero discriminant, the statement
asserts finiteness of $A$ over $R$, finite dimensionality of `lieDefect` over
$K$ and, for every geometric generic lift with free orbit,
\[
  2\dim_K ((B/\operatorname{im} A)\otimes_K V)^W + c = d.
\]
Here $c$ is the codimension of the subspace of $V$ fixed by the full inertia
image and $d$ is the order of the root discriminant along the arc. The file
proves the cokernel comparison and states this numerical formula. Identifying
the dimension with that of the local Picard group is a separate geometric step.
