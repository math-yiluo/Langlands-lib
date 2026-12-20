# The adjoint quotient for a block exchange

In `Langlands.Endoscopy.ClassicalReflection`, let $I,J$ be finite bases of
the outer block and the residual standard space. The last block is in dual
coordinates to the first, so a reversal of the ordered basis can be absorbed
in the matrix between the two blocks. All matrices have complex coefficients.
The spaces with empty $I$ or $J$ are allowed.

Write $x=(A,C,B)$ for a `Triple`. The lower representative with residual
component $D$ and the exchange matrix are

$$
 X(x,D)=\begin{pmatrix}0&0&0\\A&D&0\\B&C&0\end{pmatrix},\qquad
 w=\begin{pmatrix}0&0&U\\0&1&0\\V&0&0\end{pmatrix}.
$$

`Exchange.matrix` uses arbitrary invertible $U,V$. `ad` is actual matrix
conjugation. Its value on $X$ is upper, with blocks $UC,UBV^{-1},AV^{-1}$
in positions $12,13,23$ and the original $D$ in position $22$ (`ad_lower`).
`inv_upper` computes the reverse conjugation.

`L` is a complex matrix subspace preserved in both directions by this
conjugation. In applications take the Lie algebra for the dual form or the
whole matrix space in unitary type. `radical L R` consists of upper matrices
with these three off-diagonal blocks in the sense that the off-diagonal part
belongs to `L`, together with $D$ in the residual nilradical `R`. The maximal
case takes `R` zero. The refinement considered here uses the same middle
subspace on both sides of the exchange. A change of the target by an outer
automorphism can be absorbed by applying its inverse to the target and the
representative together. No determinant condition on the lift is used.

`pulled` is the inverse image of this radical under $\operatorname{Ad}(w)$.
`mem_pulled` proves that its elements are precisely $X(x,D)$ with $X(x,0)$
in `L` and $D$ in `R`. The proof uses the two conjugations on off-diagonal
matrices and preservation of `L`. The projection `project` to `coordinates L`
reads $x$ and is surjective by taking $D=0$. Its kernel equals `overlap`, the
intersection with the original radical inside `pulled`. Indeed any upper
matrix has zero lower entries, and $X(0,D)$ is upper. `quotient` is the
resulting linear equivalence from the submodule quotient, with no `R` in
its target. This is why adding a residual radical does not add a grade.

`descend` uses the quotient map on endomorphisms preserving the two spaces.
`preserves_of_lower` supplies this condition from a calculation of the
images of lower representatives. `dual_test` reduces equality of functionals
for the transpose of the descended map to evaluation on all $X(x,0)$,
using surjectivity of the zero-residual section onto the quotient. To act
on the contragredient one uses this transpose for the **inverse** group
element. The result is linear algebra for each preserving operator. The
choice of form, the Weil operators and the decomposition of `coordinates L`
are separate calculations.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Section 1.7 p. 25 specifies the quotient and the dual used in the
normalizer. See also §2.2 pp. 39–40 and A.5 pp. 147–148 for the classical
block exchange and the orthogonal change of target. Allowing arbitrary
middle subspaces and invertible wing maps subject to the stated invariance
is a direct extension of this block calculation.
