# The normalized operator through the induced row images

`rowQuotientFactorization` proves [`RowQuotientStatement`](StandardQuotient.md).
It gives the image factorization for p-adic general linear groups used just
before Lemma 3.3.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §3.3, pp. 68–69. Reversing the rows and setting the outer
shifts to zero gives the permutation and parameters for the first quotient
map there. Identifying the row images with specified Langlands quotients and
composing with the operator for \(w_2\) are separate questions.

## Regular presentations

Let \(g\) index the outer blocks of \(B\), with refinement \(S_g\). Fix a
permutation \(\sigma_g\) in each row. For an inversion \((a,b)\) of
\(\sigma_g\) we have \(a<b\), so the weakly decreasing real exponents give
\(\operatorname{Re}(v_{ga}-v_{gb})\ge 0\). The blocks are irreducible,
admissible and tempered. Applying
[`temperedHolomorphy`](../../Representation/NormalizedIntertwining/TemperedHolomorphyProof.md)
in each row and choosing a regular normalized presentation at \(v_g\)
proves the existence assertion.

Now take **any** such presentations \(Q_g\) and complex shifts \(t_g\). Write
\(s_{gj}=t_g+v_{gj}\) and \(w=\operatorname{diag}(\sigma_g)\).
[`exists_blockDiagonal_regular`](../../Representation/NormalizedIntertwining/SegmentRunMergeFactor.md)
gives a normalized presentation \(P\) for \(w\) regular at \(s\). It shifts
\(Q_g\) by \(t_g\), so its denominator at the shifted row is the original
denominator at \(v_g\). The block-diagonal holomorphy theorem combines these
regular presentations. All operators use the same additive character and
self-dual Haar measure.

## The maps

Let \(L_g\) be the image of the row value in the twisted product model.
For the flattened shape \(D\), the two maps are

\[
 I_D(\delta,s)\xrightarrow{q_t}I_B(L,t)
   \xrightarrow{j_t} I_{wD}(w\delta,ws).
\]

`rowQuotient` and `rowEmbedding` are definitionally `reversalQuot` and
`reversalEmb` from `SegmentRunMergeFactor`. These definitions allow arbitrary
row permutations. The parameter `refinedParameter B S v t` there unfolds to
`flatParameter B S (shiftedInner B S v t)`. Thus `reversalQuot_surjective`
and `reversalEmb_injective` apply directly. The former uses induction in
stages and the induced maps onto the images. The latter uses the induced
inclusions and the equivalence transporting the target labels.

Let \(e\) be `refinementSourceEquiv`, from induction in stages to the
flattened source. For each vector \(x\) in the latter, apply
[`blockDiagonal_value_localImage`](../../Representation/NormalizedIntertwining/RefinedLocalImage.md)
to \(e^{-1}x\). The induced quotient followed by the embedding and target
transport gives

\[
 j_t(q_t(x)) = P(s)\bigl(e(e^{-1}x)\bigr) = P(s)x.
\]

Extensionality of linear maps and intertwining maps yields the equality of
operators. Together with normalization and regularity of \(P\), this is the
required `IsNormalizedValue`.
