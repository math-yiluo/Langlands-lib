# Picard groupoid of the spectral group of units

Let $p:Z\to Y$ have a group of units $J$ with comparison
`E : UnitRestriction p J`. Given `F : UnitTorsorEquivalence E` and a
frame comparison `L : GmFrameEquivalence`, `F.lines L` is the equivalence
$$
\operatorname{PicardGroupoid}(Z)\simeq \operatorname{Tors}_{\mathrm{fppf}}(Y,J)
$$
obtained by taking frames and restricting the resulting multiplicative
torsor along $p$. Its inverse gives `F.toClass L` with values in the
ordinary Picard group of $Z$. The function is surjective and identifies
precisely the isomorphic torsors. These assertions use the unit of the
equivalence and the classification by line classes for frames.

`toClass_product` sends every contracted product to the sum of the two
classes. Take a contracted product upstairs of the two inverse images under
$F$, using affineness of the multiplicative group and `twistedTorsorStatement`.
Its restriction is a contracted product by `UnitTorsorEquivalence.product`.
The inverse counit maps induce an isomorphism from the given product to
this one by `ContractedProduct.map`. The formula follows from the product
law in the frame comparison.

For a coefficient family $a$ of degree $n+1$, `Spectral.picardEquivalence`
applies this construction to `Spectral.π X a`. Under `UnitRestrictionStatement`,
`UnitTorsorStatement` and `GmFrameStatement`, `Spectral.exists_picardEquivalence`
uses a single smooth affine commutative group over the coefficient bundle
and a single frame comparison for all parameters. For each parameter it
obtains the torsor equivalence by finiteness, flatness and local finite
presentation of the spectral projection and base change of the group of units.
It proves the sum formula on classes for that equivalence.

The motivation is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.4.1 (p. 59) and the symmetry group in §5.1 (p. 90). The construction
here concerns the group of units of the cover. It assumes the three
comparison results above and does not identify the group with a matrix
centralizer or classify Higgs pairs. It makes no reducedness assumption
and asserts no coherence of the choices of $F$ between parameters.
