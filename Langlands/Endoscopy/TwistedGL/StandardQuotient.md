# The quotient of the refined induction by row operators

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.3, pp. 68–69,
realize the induction from the Levi as the image of the operator for \(w_1\).
This module defines the two maps in that image factorization for p-adic GL and
states their properties. It allows arbitrary permutations within the rows and
an arbitrary complex shift common to the blocks of each row.

## Representations and parameters

Write \(B\) for the outer block shape, \(S_g\) for the ordered subdivision of
block \(g\), and \(D=B.\mathrm{flatten}(S)\). The refined list has labels
\((g,j)\) in row order. `TemperedRows` requires each \(\delta_{gj}\) to be an
irreducible admissible tempered representation of the corresponding general
linear group. Write \(v_{gj}\) for the real exponents, weakly decreasing in
\(j\) for each fixed \(g\), and \(s_{gj}=t_g+v_{gj}\). Here \(t_g\) is complex.
The notation \(I\) denotes normalized induction with the specified determinant
twists, as in `NormalizedIntertwining.induced`.

Fix a unitary additive character \(\psi\) and self-dual Haar measure \(\nu\).
Here \(\psi\) denotes the character used to normalize operators, distinct from
the Arthur parameter in §3.3. `RowFamilies` gives rational presentations \(Q_g\)
for the permutations \(\sigma_g\). `RegularRows` requires each to satisfy
`IsNormalizedPresentation` for these data and to be regular at \(v_g\).
The normalization is that of `Langlands.Representation.NormalizedIntertwining.Normalized`
with the Rankin–Selberg factors and self-dual measure.

## Factorization

Let \(L_g\) be the smooth image of \(Q_g(v_g)\) in the permuted twisted
product model, using `blockLocalValue` to pass between models.
`localImage` is the family \(L\) of these subrepresentations. Write
\(w=\operatorname{diag}(\sigma_g)\) for the permutation of refined blocks.
The maps have the following source and target.

\[
 I_D(\delta,s)\ \xrightarrow{q_t}\ I_B(L,t)\
   \xrightarrow{j_t}\ I_{wD}(w\delta,ws).
\]

* `rowQuotient` first applies the inverse of `refinementSourceEquiv` to
  regroup the induction. It then applies `localImageQuotMap`, the induction
  of the maps onto the row images.
* `rowEmbedding` applies `localImageEmbedding`, which induces the inclusions
  and flattens the permuted rows. `blockDiagonalTargetCast` identifies the
  resulting labels with those of the permuted target.

`RowQuotientStatement` asserts that regular normalized presentations exist,
and that for **every** such choice and every \(t\), \(q_t\) is surjective,
\(j_t\) is injective and \(j_t q_t\) is the normalized value for \(w\) at
\(s\). The extension to arbitrary shifts uses the fact that all inversions
lie within rows, where the shifts cancel in the differences of parameters.
The image factorization is modeled on `blockDiagonal_value_localImage`.

For the first operator of §3.3 one takes the weights in decreasing order
within each outer block, reverses every row and sets \(t=0\). Identifying
the resulting \(L_g\) with the particular Langlands quotients attached to
the parameter requires the classification of the row images. This statement
concerns the factorization itself and makes no assertion about that
identification or the second operator of Lemma 3.3.1.
