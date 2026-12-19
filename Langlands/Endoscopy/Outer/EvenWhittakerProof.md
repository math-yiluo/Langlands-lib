# The even orthogonal Whittaker character under reflection and splitting

`Langlands.Endoscopy.EvenOrthogonal.evenWhittaker` proves
[`EvenWhittakerStatement`](EvenWhittakerStatement.md) for every field $F$ of
characteristic zero, $m\ge 0$, $d\in F^\times$ and additive character
$\psi$ of $F$ with values in $\mathbb C$. The comparison holds over any
Galois extension $K/F$ with a chosen $r\in K$ satisfying $r^2=d$.

The standard splitting in AGIKMS §A.3 gives coefficient $+1$ to the left
row entry of each of the two final simple root vectors and exchanges them
under the middle swap. The proof derives the corresponding invariance of
§2.1 directly in the [rational coordinates](../Classical/EvenOrthogonal.md).
It concerns the standard reflection, without the rescaling of §A.3, p. 142.
See Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.2 p. 17, §2.1 p. 34 and §A.3 pp. 141–142, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Membership and reflection in rational coordinates

Let $M$ be the matrix of a rational isometry $g$. Strict lowering means
that a nonzero entry of $M-I$ has row grade strictly smaller than column
grade. In `lower_product`, multiplying a strictly lowering matrix on the
left and right by block upper triangular matrices for `grade` preserves
strict lowering. Indeed, a nonzero product term would require the grades
to increase weakly from the row to the column, with a strict increase at
the middle factor.

`mem_iff` shows that strict lowering of $M-I$ suffices for membership in
`unipotent m d`. Ordering the indices by `position` separates the two
middle axes of equal grade. In this order $M$ is upper triangular with
unit diagonal, hence has determinant one. The lemma `mem_special_iff`
places $g$ in the special group. Also $M$ is block upper triangular for
`grade`, so `Matrix.blockTriangular_inv_of_blockTriangular` gives the same
property for $M^{-1}$. Applying `lower_product` to $M^{-1}(M-I)I=I-M^{-1}$
gives the required inverse condition. The converse is part of the subgroup
definition.

Write $E$ for the rational matrix of $\epsilon$. It is diagonal and changes
only the sign of the second middle coordinate $y$. By `epsilon_sq` and
`lower_product`, the matrix $EME-I=E(M-I)E$ strictly lowers grades whenever
$M-I$ does. Thus $v=\epsilon g\epsilon$ belongs to the subgroup for $g$
in it and satisfies $\epsilon g=v\epsilon$. All the rows and columns in
`whittakerSum` avoid $y$, so every summand is unchanged. The value of
`whittaker m d ψ` in $\mathbb C$ is $\psi(\mathrm{whittakerSum}(g))$ by
definition. This proves the character equality in `Outer.Preserves`.

## Split matrices

Let $C$ be `changeBasis m r`, $M_K$ the entrywise extension of $M$, and
$A=CM_KC^{-1}$. The theorem [`sourceStatement`](../Classical/EvenOrthogonalSource.md)
gives invertibility of $C$ and the equation $A^tJA=J$ for the split polar
matrix $J$. Since $C$ mixes only the middle coordinates, it and its inverse
are block upper triangular for `grade`. In `lower_iff`, applying
`lower_product` in both directions to $A-I=C(M_K-I)C^{-1}$ and using
injectivity of $F\to K$ transports strict lowering exactly.

Write $L,R$ for the middle indices in increasing order. For an upper
unitriangular $A$, the only possible obstruction to strict lowering of
$A-I$ is $A_{LR}$. The matrix $J$ interchanges each index $k$ with its
opposite $k^*$. Taking the $(R,R)$ entry gives

$$
0=J_{RR}=\sum_k A_{kR}A_{k^*R}=A_{LR}A_{RR}+A_{RR}A_{LR}=2A_{LR}.
$$

Every other term contains an entry strictly below the diagonal in column
$R$. Characteristic zero passes from $F$ to $K$, so `middle_zero` gives
$A_{LR}=0$. This proves the reverse implication in `split_iff`. The forward
implication follows from the order of the grades alone.

Finally `compare_sum` evaluates $CM_K=AC$ at each left row and its chosen
successor column. For a successor on the left hyperbolic wing the entry
is unchanged. For the last row, $C$ sends the rational $x$-axis vector to
the sum of the two middle basis vectors. The corresponding entry of $M_K$
is therefore the sum of the entries of $A$ in columns $L,R$. Summing gives
the split formula on the full group. When $m=0$ both sums are empty and the
middle-column calculation still applies.
