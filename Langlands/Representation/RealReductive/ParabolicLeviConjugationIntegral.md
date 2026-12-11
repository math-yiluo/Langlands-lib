# Integration over the regular Levi conjugation fibres

Let \(a\) be a class function on the Levi slice and \(w\) a measurable
function on the zero group. On a quotient class \(q=[x,z]\), put
\(g=x^{-1}zx\). The quotient integrand is
\(w(g)a(z)/\sqrt{d(q)}\), where \(d\) is the absolute transverse determinant of
`ParabolicLeviConjugationPushforward`. If \(a\) is continuous, the Levi class
function descends through `ConjugationQuotient.continuous_lift`.
If \(a\) is continuous on the ambient regular slice and vanishes on its
complement, the quotient map gives continuity of the descended function on the
open regular preimage. Its extension by zero is measurable.

The density is \(\bigl(J_N(z)\exp(\rho(H(z)))\bigr)^2\) in product coordinates.
Multiplication by this density leaves the factor
\(J_N(z)\exp(\rho(H(z)))\), with zero contribution at the zero set of the
density. Integration against the weighted quotient measure therefore reduces
to integration against the compact, nilradical and Jacobian-weighted Levi
measures, with the scalar from the forward Haar formula.

The preimage of the ambient regular locus has full quotient measure by
`ae_isRegular_leviSlice` and conjugation invariance of regularity. On that
preimage `exists_leviConjugation_pushforward` supplies the local open
embeddings. For measurable quotient weights with an integrable coordinate
integrand, `Analysis.integrable_restrictedFiberSum_of_locally` proves
integrability of the fibre sum and identifies its integral with the product
coordinate integral. The continuous version applies this result using the
measurability of the descended continuous weights.
