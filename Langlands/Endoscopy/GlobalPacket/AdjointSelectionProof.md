# Computing the adjoint sign on a block representative

`Langlands.Endoscopy.GlobalPacket.adjointSelection` proves [the comparison and the rank-three test](AdjointSelection.md). The two branches use the same calculation of the determinant. The local representation and root-number inputs differ as in [AdjointBlocks](AdjointBlocks.md) and [SourcePairs](SourcePairs.md). The proof is a finite-dimensional derivation of the product in Arthur §4.6 and Mok §5.8 under those inputs.

## Which columns contribute

Write $d_i$ for the length of block $i$ and $x_i$ for its coordinate in $\mathbb F_2$. For $g$ lifting $x$, left multiplication by $g$ on the projector $P_i$ has scalar $(-1)^{x_i}$. Right multiplication by $g^{-1}$ has the same scalar. In particular both $P_i X P_j$ and $P_j Y P_i$ have conjugation scalar $(-1)^{x_i+x_j}$. In `diagonal_lam`, fix one coordinate each in the parameter and plane factors. Comparing the conjugated basis vectors with `centralizer_action` by linear independence shows that the multiplicity matrix is diagonal. Its entries use the two block indices of each individual column. Different columns of a single multiplicity space need not have the same support.

The [reduced determinant formula](../../Stabilization/StandardModel/AdjointSignProof.md) starts with the symplectic parameter factors of root number $-1$ and drops the factors with trivial plane action at $-1$. By `plane` and `parity` the remaining columns must be in mixed cells, oriented from odd $d_i$ to even $d_j$. For such a column `Aligned` expresses symplecticity and equality of the parameter root number with the completed pair product $C_{ij}$. These facts are derived separately below. By `SourcePairs.signs` each product for $i\ne j$ is $1$ or $-1$. Thus `column_sign` and `value_sum` write the determinant as the parity character of the sum over mixed columns of
$$
 (x_i+x_j)b_{ij},\qquad b_{ij}=\mathbf 1_{C_{ij}\ne 1}.
$$

## Counting a fibre by weight one

For each mixed cell, `weight_count` restricts the weight-preserving bijection in `TensorWeights` to the lines of weight one. A plane of positive even dimension $n$ has exactly one such line, at index $n/2-1$ starting from zero. Hence projection to the column gives a bijection on this side. On the other side write $d+e=2m+1$. The pair of indices $(a,b)$ has weight one exactly when $a+b=m-1$. For $d\le e$ every $0\le a<d$ gives exactly one $b=m-1-a$ in $[0,e)$. For $e\le d$ exchange coordinates. This proves that the number of columns is $\min(d,e)$.

`cell_sum` and `edge_sum` now group by the fibres of `Model.cell`. In the full block form the weight $w_{ij}=b_{ij}\min(d_i,d_j)$ in $\mathbb F_2$ vanishes on the diagonal by definition, on two even lengths by parity, and on two distinct odd lengths by `Orthogonal`. By symmetry $w_{ij}=w_{ji}$. Splitting the row sum into the two orientations and interchanging the indices in one of them gives
$$
 \sum_i x_i \sum_j w_{ij} = \sum_{d_i\ \mathrm{odd},\ d_j\ \mathrm{even}}(x_i+x_j)w_{ij}.
$$
This is `form_sum`. It uses no root-number input for equal indices.

## Identifying the local products

For the ordinary group, `Rectangles` and `OrdinaryData.Compatible` give symplecticity and place-by-place equality for the tensor. The finite products agree by congruence. For the unitary group, `UnitaryData.Compatible` on the exchanged rectangles supplies symplecticity and the local identity
$$
 f(v)=l(v)^{m_i m_j}\prod_{w\mid v} b(w)
$$
for the conjugated second label. Here $b(w)$ denotes the local pair value. To multiply it globally, `over_places` takes the union of the supports of $f,l$ and the image of the support of $b$ under restriction of places. Above this finite set take all fibres. `mem_placesAbove` identifies the fibre in this union with the entire set of places above each retained place, including both places at a split prime. Regroup the finite product by restriction. The extra power of the product of $l$ is one. Both local arguments apply before testing whether the root number is $-1$.

## From lifts to selection

`compare_lifts` uses `epsilon_mk` for the block form and `epsilon_proj` for the source component character. The explicit product follows by `epsilon_formula`. A lift exists for every legal vector by `Presents`, and the equality holds on every such lift. Thus the source test is equivalent to `Test` on exactly the legal vectors. Apply the [selection equivalences](Selection.md) on the full vector space and the determinant kernel. In even orthogonal type [the row criterion](SelectionProof.md) allows one common determinant correction.

## Rank three

The proof of `ThreeTest` uses the stated analytic values and invariance under conjugation. With $c\chi=\chi^{-1}$ the twist $\eta=(\chi^2)^{-1}$ is unitary, is trivial on the base by the restriction hypothesis and satisfies $c\eta=\eta^{-1}$. Thus it cancels in $(\alpha\eta)c(\beta\eta)$. The mixed conjugated product stays $\chi^{-1}$, while the two ordinary products are $\chi^3$ and $\chi^{-1}$. Evaluating with the supplied root values gives $+1$ in both conjugated cases and $-1,+1$ in the ordinary cases. The [source example](AdjointSelection.md) explains the normalization of those inputs.
