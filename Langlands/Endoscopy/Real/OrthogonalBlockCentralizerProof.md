# Independent signs in the orthogonal centralizer

`Langlands.Endoscopy.Real.orthogonalBlockCentralizer` proves
[`OrthogonalBlockCentralizerStatement`](OrthogonalBlockCentralizerStatement.md).
For a supplied decomposition into pairwise inequivalent irreducible
orthogonal blocks, each block contributes one independent sign to the full
centralizer. Only signs on odd-dimensional blocks affect the determinant.
Thus the special centralizer has index two if some block has odd dimension
and equals the full centralizer otherwise.

## Equivariant projections and the form

Let $V$ carry the standard form $B$ of dimension $2(m+1)$. Write
$V_i=\mathbb C^{d_i}$, with action $R_i$, and let $p_i$ and $j_i$ be the
projection and inclusion given by `D.coord`. Equivariance of the coordinates
gives $j_iR_i(\gamma)=\rho(\gamma)j_i$. Each vector $x$ is the sum of the
$j_i p_i x$.

In `schur`, take an equivariant linear map $T:V\to V_i$. Its restriction
$Tj_k$ intertwines $R_k$ and $R_i$. For $k\ne i$ this space of intertwiners
is zero by irreducibility and inequivalence. For $k=i$, Schur's lemma over
$\mathbb C$ gives $Tj_i=c\,\mathrm{id}$ by
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`.
Summing the restrictions gives $T=c p_i$.

The coordinate equivalence need only be linear and equivariant. To see why
it exhibits orthogonal summands, `pair_block` takes the nondegenerate
invariant form $b_i$ supplied by `D.parity i`. Its isomorphism to the dual
space defines $T:V\to V_i$ by

$$
b_i(Tx,y)=B(x,j_i y).
$$

Test the two vectors $T\rho(\gamma)x$ and $R_i(\gamma)Tx$ against
$R_i(\gamma)y$. Both pairings equal $B(x,j_i y)$ by invariance. These test
vectors range over the block, so nondegeneracy gives equivariance of $T$.
Applying `schur` shows that $B(x,j_i y)$ depends on $x$ only through $p_i x$.
In particular, distinct blocks are orthogonal.

## The full centralizer

For a linear automorphism $g$ with $p_i g=c_i p_i$, `diagonal_isometry`
uses bilinearity to obtain

$$
B(gx,g j_i y)=c_i^2 B(x,j_i y).
$$

For every $i$, the vector $j_i\mathbf 1$ is nonzero since $d_i>0$.
By `form_nondegenerate` it pairs nontrivially with some $x$. An isometry
therefore has $c_i^2=1$. Conversely, if all these squares are one, summing
the displayed identity over the blocks of the second argument proves
preservation of $B$.

Let $s:\mathbb Z/2\to\mathbb Z^\times$ send $1$ to $-1$. For a vector
$a\in A=(\mathbb Z/2)^I$, `signs` scales block $i$ by $s(a_i)$. This
involution preserves $B$ and commutes with $\rho$ by linearity of the
block actions. Its action on the vector with every coordinate equal to one
recovers all signs. For surjectivity, apply `schur` to $p_i g$ for any
centralizing isometry $g$, then use the square condition to recover $a_i$.
Multiplication of signs gives the group isomorphism `signEquiv`. This
proves finiteness of the full centralizer. The special centralizer is finite
by the kernel equivalence in
[`evenParameterCentralizer`](EvenParameterCentralizerProof.md).

## Determinant and stability

`det_signs` indexes individual coordinates by pairs $(i,k)$ with
$k\in\mathrm{Fin}(d_i)$, using `LinearEquiv.piCurry`. In these coordinates
the matrix is diagonal with entry $s(a_i)$ at $(i,k)$. Conjugation preserves
the determinant, so `Matrix.det_diagonal` and `Fintype.prod_sigma` give

$$
\det(g_a)=\prod_i s(a_i)^{d_i}=s\left(\sum_i a_i d_i\right).
$$

Here $g_a$ is the isometry defined by $a$, and the signs in the determinant
are viewed in $\mathbb C$. By `evenParameterCentralizer` this is also the
complex image of `parameterComponent`. Injectivity of the integer cast
gives the formula in $\mathbb Z^\times$. Thus $g_a$ belongs to the special
group exactly when $a$ belongs to `D.family.plus`.

The all-ones vector $z$ acts by $-\mathrm{id}_V$. Equality of dimensions
under `D.coord` gives $\sum_i d_i=(m+1)+(m+1)$, so its additive determinant
is zero. The occurrence relation is equality, hence every generator of
`D.family.relations` is $e_i+e_i=0$.

By `evenParameterCentralizer`, outer stability is equivalent to surjectivity
of the component map. The sign isomorphisms and the determinant formula
identify this condition with surjectivity of the determinant on
$A/(\mathrm{relations}+\langle z\rangle)$. Indeed every sign vector gives a
class there, and every class lifts to a sign vector with the same determinant.
[`Packet.evenComparison`](../Packet/EvenComparison.md) gives the odd-dimension
criterion for that quotient. The full centralizer description itself retains
the scalar $-\mathrm{id}_V$.

This calculation treats the multiplicity-free orthogonal case of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.5,
p. 20 and Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The dimension weight is that of the entire summand in §1.5. The proof
assumes the block decomposition and tests the stability condition used
in E.1.
