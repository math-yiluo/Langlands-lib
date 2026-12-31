# Changes between general linear product charts

This is the product case of the block pullback in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §§1.7 and 2.5. It applies when both charts consist entirely
of general linear groups, as for the special orthogonal completed
flags of `ArchimedeanWingLevi` and `ArchimedeanWingExchange`.

The widths agree under a bijection $p$ of the source labels with the
target labels. `productSource` transports the chart by that equality.
For each target label $j$, let $D_j$ have substitution $\alpha_j$ and
character $\chi_j$. In the target chart $f$, `permuteProduct_action`
gives the action at $f(b)$ on the original Hilbert space as

$$
 \left(\prod_i \chi_{p(i)}(b_{p(i)})\right)
 \pi\left(e\left((\alpha_{p(i)}(b_{p(i)}))_i\right)\right),
$$

where $e$ denotes the transported source chart. `productSubstitution`
and `productTwist` give the two continuous homomorphisms in this
formula. `IsProductModel.permute` uses `TensorRealization.changeFactors`
with identity isometries after transporting widths. This yields the
completed Hilbert model with factor $D_j$ applied to the original
factor at $p^{-1}(j)$.

`IsRealProductParameter.permute` specializes the formula to optional
inverse transpose and an imaginary determinant twist in each target
block. `IsRealMatrixParameter.signed` gives representatives satisfying
`RealLevi.IsSignedImage`, including on the nonidentity Weil component.
`IsComplexProductParameter.permute` also permits field conjugation. It
uses `complexSigned_parameter` and gives the ordered character lists
`permuteCharacters`. Both conclusions include the temperedness of the
new factors. They concern the labelled products and allow independent
signs, without imposing a Weyl group realization on the substitutions.
