# Integral sections from the differential of the centralizer action

Ngô's Lemma 3.5.3 in *Le lemme fondamental pour les algèbres de Lie*,
p. 44, tests integrality of the conjugate of the reference element by
integrality of the conjugates of all elements of its centralizer Lie
algebra. Here the condition is formulated on framed torsors.

Let \(\theta:J\to G\) be a disc homomorphism and identify the given
\(G\)-space \(V\) with the Lie kernel by a `LieChart`. For an integral
action on a framed torsor \(P\) and a global element \(j\) of
\(\operatorname{Lie} J\), `lieSection` constructs a section of the
associated bundle with fibre \(V\). On the test \(P\) itself, evaluate
the differential at the identity map of \(P\) on the restriction of \(j\)
and apply the inverse pulled-back chart. Naturality identifies the
result at every test point with the differential there. Its conjugation
formula gives equivariance. Projection to the original group on the
puncture gives the prescribed value \(d\theta(j)\) in the frame.

`SpringerDatum.LieIntegral` requires such a section for each global
element \(j\). If the reference section is \(d\theta(j_0)\), the section
for \(j_0\) alone gives the Springer condition. This proves
`detectedBy_of_lie`. If every Springer section also supplies an integral
action (`Extends`), `sections_iff_lieIntegral` identifies the Springer
condition with `LieIntegral`. The existence of the lift \(j_0\) and
the extension property are explicit hypotheses.
