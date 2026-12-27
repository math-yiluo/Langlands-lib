# Compound character rows in Levi transport

Arthur, *A stable trace formula I*, §6, pp. 83–85, (6.1)–(6.5)
and pp. 88–89, gives the spectral analogue of the compound forms
and the expansion (6.6). The comparison of Levi terms in §10,
Theorem 10.6, pp. 143–144, uses that expansion. This module proves
the equality of values needed in `LeviCorrespondence.Transport` for
rows satisfying the following matching conditions.

Fix a test \(f\), a star Levi \(R\), a datum \(d\) and an index
\(\phi\) of the extension sum \(D\). Fix also a datum \(j\) and
an index \(\eta\) of the orbit rows \(A\). A `CompoundMatch` chooses
a `CompoundTerm` on an ordinary component and makes two identifications.

* The extensions entering \(B=D.B(R,d,\phi)\) correspond bijectively
  to the known translates of `Partial`. Each extension has exactly the
  elliptic weight of its translate and the same value at \(f\).
  `CompoundTerm.piece` is the stable form evaluated after transfer,
  before multiplication by that weight. In the nonquasisplit case the
  known translates exhaust the full sum. In the quasisplit case the
  chosen invariant functional is the ordinary row on the component
  test, as in the supplementary definition (6.3).
* The ordinary representation indices embed in the enlarged labels.
  On the image, the transfer factors agree with the finitely supported
  coefficients \(\delta\), and the ordinary values are the invariant
  characters of the component test. The factors vanish off the image.

`proper` changes variables in the finite extension sum, obtaining
`Partial.proper` on the transported test. `invariant` then identifies
the invariant value with the ordinary row. In the nonquasisplit case
this uses `Partial.complete`, hence the unitary-centre comparison,
regular limits and Levi descent of `CompoundDescent`. In the
quasisplit case `stable` also identifies \(I-B\) with the residual
form of the compound term. The comparison uses Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.7–8,
pp. 1198–1200, with the hypotheses of the imported constructions.

`hasSum` adds the proper part back to `CompoundTerm.form_apply` and
extends the finite sum by zero along the embedding. Thus `row` gives
\[
 I(R,d,\phi;f)=
 \sum_\rho \Delta_j(\eta,\rho)\,A.\mathrm{value}(\rho).
\]
No finiteness of the ambient set of labels is required.

`compoundTransport` combines these equalities with given bijections
of data and indices preserving weights and coefficients. It also
permits a nonquasisplit row with identically zero transfer factors
when `TensorLimit` supplies the nonrelevant tensor approximation.
The extension sum then vanishes by `endoscopic_zero`, using the
explicit auxiliary descent hypothesis of the local weighted character
theory. This establishes transport under the stated identifications.
The existence of matches for general spectral parameters, the required
limits, auxiliary descent and the vanishing of the factors in the
nonrelevant case remain separate inputs.
