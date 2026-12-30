# The canonical unramified splitting on points

`UnramifiedChiStatement` concerns the point cover in Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. 148 (2026), Remarks 3.4.10 (p. 1247), 3.6.1(1) (p. 1249),
3.6.3(3) and 3.6.5 (p. 1250). It identifies the genuine character
used on the internal roots in the Baer sum calculation of
Fintzen–Kaletha, *Supercuspidal representations and types via double
covers and the Fourier–Weil representation*, arXiv:2611.31396v1,
§4.7, p. 66.

Let `F` be a nonarchimedean local field, `K` a finite Galois splitting
field with the extended absolute value, and `D` a signed cover datum.
For a symmetric index \(a\), the subgroups `D.pairUnits a` and
`D.fieldUnits a` are the multiplicative groups of \(F_{\pm a}\) and
\(F_a\) inside `K`. The unramified hypothesis is given in terms of
value groups. `D.SharedUniformizer a π` requires that \(\pi\) belong
to the pair field, have absolute value less than one, and generate by
its absolute value the value group of the index field. This expresses
ramification index one for the quadratic extension of local fields.
It imposes no restriction on the ramification of the splitting field
over `F`.

The inputs are `D.IsDoubleCover`, the character descent and change
laws `D.CharacterFormulas`, the existence of some algebraic χ-data
and a shared uniformizer for each symmetric index. The first three
inputs allow separation of the general local results from this
specialization. For example `CoverDatum.exists_continuous_chi` supplies
the third under its characteristic-zero hypotheses.

The conclusion gives continuous χ-data trivial on asymmetric indices
and on the units of absolute value one at symmetric indices. At a
symmetric index \(a\), the formula is \(\chi_a(x)=(-1)^n\) when
\(|x|=|\pi|^n\), for every shared uniformizer. Uniqueness is asserted
on the index fields, since the ambient functions on `Kˣ` may have
arbitrary other values.

All these data define the same genuine character \(\theta\) with
\(\theta^2=1\). The unique homomorphic section on which it is trivial
and the isomorphism \(y\mapsto(\operatorname{pr}(y),\theta(y))\)
with the product are continuous. The statement makes no assertion
about splitting the finite Galois form of the L-group.
