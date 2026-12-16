# When the special orthogonal centralizer is finite

`Langlands.Endoscopy.Real.orthogonalBlockExistence` proves
`OrthogonalBlockExistenceStatement`. Let $\Gamma$ be any group and let
$\rho$ act by isometries of the complex orthogonal model $V$ of dimension
$2(m+1)$. Suppose the standard representation on columns is completely
reducible. Then the centralizer of $\rho(\Gamma)$ in $\mathrm{SO}(V)$ is
finite if and only if the representation is a sum of pairwise inequivalent
irreducibles of orthogonal type. Finiteness here is literal, including in
dimension two.

The motivating centralizer calculation is at the end of Appendix E.1 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
pp. 195–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument below derives the criterion directly from complete reducibility
and the self-adjointness of commuting operators. It needs no assumption
about stability under an outer automorphism.

## Coordinates on the simple summands

In `decompose`, the column representation becomes a semisimple
$\mathbf C[\Gamma]$-module. A finite spanning set over $\mathbf C$ also
generates over the group algebra. Thus
`IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp` supplies a finite
direct sum of simple submodules indexed by `Fin n`. Each submodule is
finite dimensional over $\mathbf C$ by its inclusion into the given space.

For each such module, `simple_block` chooses a basis and expresses the
group action by invertible matrices. The basis coordinates intertwine the
action of each group element with matrix multiplication on columns.
`MonoidAlgebra.equivariantOfLinearOfComm` therefore makes this bijection
linear over the group algebra, transferring simplicity to the column
module. This proves irreducibility, and nontriviality gives positive
dimension. Identifying the finite direct sum with a product, applying the
basis coordinates in each factor and using `model_action` for
`orthogonalBasis` gives an equivariant linear equivalence
$c:V\to\prod_i V_i$.

## Self-adjointness detects the two block conditions

Assume the special centralizer is finite. By `evenParameterCentralizer`
the full isometry centralizer is finite too. Apply
`FiniteIsometryCentralizerStatement.selfadjoint` with
`finiteIsometryCentralizer` and `EvenOrthogonal.form_nondegenerate`.
Every equivariant endomorphism of $V$ is then self-adjoint for the
symmetric bilinear model form $B$.

Write $p_i$ for the $i$-th coordinate of $c$ and $a_i$ for insertion in
that coordinate followed by $c^{-1}$. Both are equivariant. Given an
intertwiner $f:V_i\to V_j$, the lemma `entry` applies self-adjointness to
$a_j f p_i$ and obtains

$$
 B(a_j f p_i x,y)=B(x,a_j f p_i y).
$$

* For $j=i$ and $f=1$, take $x=a_i u$. Then $B(a_i u,y)$ depends only
  on $p_i y$. If $u$ pairs to zero with its whole block, $a_i u$ pairs
  to zero with all of $V$, hence $a_i u=0$ and $u=0$. This proves
  `nondegenerate`. In `parity`, the pullback of $B$ along $a_i$ is
  symmetric, so it is nondegenerate on both sides. Equivariance of $a_i$
  and invariance of $B$ give the required invariant pairing of untwisted
  parity $+1$.
* For $i\ne j$, suppose $f$ is an equivalence. Take $x=a_i\mathbf 1$,
  where $\mathbf 1$ is the all-ones column, and $y=a_j v$. The right
  side vanishes since $p_i a_j=0$. Nondegeneracy on $V_j$ forces
  $f(\mathbf 1)=0$. Injectivity contradicts the positive dimension of
  $V_i$, proving `distinct`.

These data give `OrthogonalBlocks ρ (Fin n)`. Conversely, for any such
blocks `orthogonalBlockCentralizer` computes the sign action and gives
finiteness of the special centralizer directly.
