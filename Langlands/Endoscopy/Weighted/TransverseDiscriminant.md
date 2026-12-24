# The inverse relative discriminant at a transverse pair

`ToralPoint.Transverse F Z S i` places the following conditions on the
absolute root values of a toral parameter over a separable closure.
The root \(i\) lies outside \(S\) and has valuation one, in the
normalization giving a base uniformizer valuation one. All roots
outside \(S\) except \(i\) and its opposite have valuation zero.
The opposite has valuation one by linearity and invariance under
negation. These are the relative valuation conditions from the
discriminant calculation in Halleck-Dubé, Lemma 16.22, pp. 161–162.
The definition allows arbitrary valuations inside \(S\).

Write \(q\) for the size of the residue field. For any cocharacter whose
zero roots \(R\) contain \(S\), `LocalLieFamily.face_ratio_of_order`
gives

\[
 \frac{|D_{L_R}(Y)|^{1/2}}{|D_G(Y)|^{1/2}}=q^n
 \qquad\text{if}\qquad
 v\left(\prod_{j\notin R} Z(\alpha_j)\right)=2n .
\]

This holds on every rational class of the regular parameter represented
by \(Z\). The proof splits the ambient product into the face product and
its complement, uses `OrdinaryChart.discriminant` and
`OrdinaryChart.face_discriminant` to descend both discriminants, and
converts their orders to normalized absolute values. Regularity makes
both products nonzero.

If \(i\in R\), then its opposite is also in \(R\), so the omitted
product is a unit. `face_ratio_of_unit_roots` gives equality to one
and `faceUnitRatio_of_transverse` gives the bound for integral
factorization. If \(i\notin R\), removing the two distinct opposite
roots leaves a product of units. Thus \(n=1\) and
`face_ratio_of_transverse` gives \(q\). In particular this holds in
each chart for the original Levi by `chart_ratio_of_transverse`.
