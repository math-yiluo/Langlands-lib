# Regular square matrices are precisely the cyclic matrices

`Langlands.regularMatrixCyclic` proves
[`Langlands.RegularMatrixCyclicStatement`](RegularMatrixCyclicStatement.md).
For every field $k$ and every $A\in M_n(k)$, let $Z(A)$ be the subalgebra of
matrices commuting with $A$. Then

$$
\dim_k Z(A)=n \quad\Longleftrightarrow\quad
\exists v\in k^n,\quad \det [v,Av,\ldots,A^{n-1}v]\ne 0.
$$

The right side is [`HasCyclicMatrixVector A`](CyclicMatrixTranspose.md).
The theorem includes finite fields, arbitrary characteristic and $n=0$.

## Evaluation at a cyclic vector

Suppose $v$ is cyclic. By `exists_aeval_mulVec_of_cyclicVectorMatrix`, every
vector has the form $q(A)v$ for some $q\in k[X]$. Evaluation at $v$ gives a
surjective linear map $Z(A)\to k^n$ because $q(A)$ itself commutes with $A$.
This map is also injective. Indeed, for $S,T\in Z(A)$ with $Sv=Tv$,
`commute_aeval_of_commute` gives

$$
S q(A)v=q(A)Sv=q(A)Tv=T q(A)v.
$$

As these vectors $q(A)v$ exhaust $k^n$, we get $S=T$. The resulting linear
isomorphism proves `finrank_centralizer_of_hasCyclicMatrixVector`.

## A centralizer of dimension $n$ forces a generator

Let $R=k[X]$ act on $k^n$ by $X\cdot w=Aw$. This module is finitely
generated and torsion (`Module.AEval.isTorsion_of_finiteDimensional`).
The structure theorem over a principal ideal domain
(`Module.equiv_directSum_of_isTorsion`) gives a finite decomposition

$$
t:k^n\simeq D=\prod_i R/(p_i^{e_i}), \qquad t(q(A)w)=q\cdot t(w),
$$

where each $p_i$ is irreducible. In `exists_primary_decomposition`, Lean
passes from the direct sum to the finite product and restricts scalars to $k$.
The identity `toLin'_aeval_apply` relates polynomial evaluation on the
linear map to evaluation on the matrix.

If the ideals $(p_i^{e_i})$ are pairwise coprime, the Chinese remainder
theorem (`Ideal.quotientInfToPiQuotient_surj`) makes $R\to D$ surjective.
Thus $1$ generates $D$ as an $R$-module, and $v=t^{-1}(1)$ generates $k^n$.
This is the argument in `hasCyclicMatrixVector_of_equiv_pi_quotient`.

Otherwise, choose distinct $i,j$ with noncoprime ideals. Both exponents
are positive, and irreducibility gives $p_j\mid p_i$. The map

$$
g:R/(p_i^{e_i})\longrightarrow R/(p_j^{e_j}),\qquad
[f]\longmapsto [f p_j^{e_j-1}]
$$

is well defined because $p_j^{e_j}$ divides $p_i^{e_i}p_j^{e_j-1}$.
It is $R$-linear and $g(1)\ne 0$ because $p_j^{e_j}$ does not divide
$p_j^{e_j-1}$ (`exists_linearMap_quotient_ne_zero`).

For a $k$-linear endomorphism $S$ of $D$, `matOf t S` is the matrix of
$t^{-1}St$. If $S$ commutes with the action of $X$, this matrix lies in
$Z(A)$ by `commute_matOf`. In particular, multiplications by elements of
$D$ give an $n$-dimensional subspace of $Z(A)$, since evaluation at $1$
recovers the multiplier and $\dim_k D=n$. The map $F=\iota_j g\pi_i$
also commutes with $X$. On the vector supported at $i$ with value $1$,
its $j$-coordinate is $g(1)\ne 0$, whereas every multiplication has zero
$j$-coordinate there. This proves strict inclusion and hence
$\dim_k Z(A)>n$ (`lt_finrank_centralizer_of_equiv_pi_quotient`).

Consequently, the dimension hypothesis in
`hasCyclicMatrixVector_of_finrank_centralizer` forces the coprime case.

## From a generator to a cyclic vector

For $n>0$, write any vector as $p(A)v$. By Cayley–Hamilton
(`Matrix.aeval_self_charpoly`) we may replace $p$ by its remainder $q$
modulo the characteristic polynomial. Its degree is less than $n$, so
`cyclicVectorMatrix_mulVec` expresses $q(A)v$ as the Krylov matrix
$[v,Av,\ldots,A^{n-1}v]$ applied to the coefficient vector of $q$.
The matrix is therefore surjective, hence invertible by
`Matrix.mulVec_surjective_iff_isUnit`. For $n=0$ the empty determinant
is $1$. This proves `hasCyclicMatrixVector_of_forall_aeval` and completes
the converse.

## Relation to regularity

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §1.2, p. 10, defines regularity by the
group centralizer having dimension equal to the rank. For $\mathrm{GL}_n$
this group is the nonempty open subset of $Z(A)$ where the determinant is
nonzero, so its dimension is $\dim_k Z(A)$. In §§3.6–3.6.1, pp. 45–46,
Ngô describes the regular locus of the affine Springer fibre for
$\mathrm{GL}_r$ with $r<p$ using free lattices over the polynomial quotient
algebra $B$. The theorem here proves the field-level matrix criterion by
linear algebra. The geometric comparison only motivates the criterion.

The cited edition has literature ID `ngo-2010-fundamental-lemma-published`
and SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
