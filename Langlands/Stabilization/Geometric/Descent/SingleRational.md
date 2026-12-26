# One rational coefficient per class

Arthur, *A stable trace formula II. Global descent*, Theorem 1.1(a),
pp. 14–15, (1.8), takes the central datum to be trivial and the derived
group simply connected. The indexing classes are the rational
semisimple classes of the original group mapping to the prescribed
local class. `TrivialQuotient.SingleDescent` records this formula for
a specified sum using the identity central extension with rank-zero
torus. It uses the original levels $K$ and includes finite support of
the weighted outer sum.

For any central extension, `InvariantSum.singleInner` uses the endoscopic
elliptic coefficient of the chosen unipotent coordinate at each nonzero
weight, and zero at the other classes. Suppose the **quotient** has simply
connected derived group on every component. The image of the chosen
semisimple lift is semisimple. By `semisimpleCentralizer` the full
centralizer of that image is connected. The Jordan identity for the
chosen coordinate and `endoscopicValue_of_connected` then reduce the
inner orbit sum in (2.8), p. 25, to this one value, including cancellation
of the component denominator. For the identity extension the level
images equal $K$. Substitution gives `singleDescent_iff`, including
both support conditions. For any extension with empty rational fibre,
(2.8) with finite support is equivalent to the vanishing of the ambient
endoscopic elliptic coefficient, since the weighted sum is zero.

For a measured system under the hypotheses of `MeasuredSystem.noncentral_iff`
(admissibility, noncentrality, the dimension statement and induction on
the specified smaller cases), this proves that the single-coefficient
identity is equivalent to ambient equality at the label. In the quasi-split
case the elliptic recursion supplies the equality as in
`MeasuredSystem.noncentral_of_quasiSplit`. These implications use the
identified system of coefficients and measured data. They do not assert
existence of those data or prove (1.8) on the whole extended elliptic set.
