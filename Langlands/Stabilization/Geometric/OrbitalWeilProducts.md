# Weil normalization on central height fibres

The stable orbital products in Arthur, *A stable trace formula III*,
§3, pp. 39–41, motivate a comparison of quotient measures. This
module gives a sufficient condition for the comparison in terms of
Haar measures and integrals of compactly supported continuous functions.

Let \(y=(y_i)\) be in a finite product of locally compact second
countable Hausdorff groups. Write \(C_i\) for the centralizer of
\(y_i\) and \(C\) for that of \(y\). Given local quotient measures
\(n_i\), `WeilData` specifies bi-invariant Haar measures on each
group and on \(C_i\) satisfying the Weil formula for \(n_i\).
`WeilData.Compatible` requires a bi-invariant Haar measure on \(C\)
whose image in the product group is the product of the images of
the local centralizer measures. It also requires the Weil formula
with this centralizer measure, the product ambient measure and the
specified full quotient measure \(\nu\).

`compatible_iff` proves that for fixed local data this holds exactly
when the canonical product homeomorphism sends \(\nu\) to
\(\prod_i n_i\). The forward direction uses the product theorem for
left quotients. Conversely, that theorem's existence counterpart
supplies a compatible measure with the prescribed product image.
Injectivity of pushforward by a homeomorphism identifies it with
\(\nu\). `compatible_map_iff` pulls this criterion back along another
homeomorphism of orbit spaces.

For a point on the central height domain, `WeilNormalized` uses the
homeomorphism induced by inclusion in the full product. By
`weilNormalized_iff`, the condition is equivalent to existence of the
local data together with equality of the given quotient measure and
`productMeasure` on the height domain.

`FactorChoice.WeilCompatible` applies this test to the transported
measures for all admissible tuples in a regular stable class.
Equality of the two measures forces the positive scale to be one,
by evaluating on a set of finite positive measure. Thus `weil_factors`
gives a common scalar per stable class times the product of local
weights from `shifted`, provided the measured places cover the
regular classes and the transported measures pass the test for the
chosen local references. The test remains a hypothesis on the
regular normalization.
