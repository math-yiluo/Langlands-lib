# Constructing the comparison from the averaged tests

`Langlands.Endoscopy.Generic.classicalComparison` proves
`ClassicalComparisonStatement`. It applies the averaging of AGIKMS
Remark 1.6.2(3) and the product description in §1.6 to the regular
character test in §D.3.

The argument is the theorem `classicalComparison_of_inputs`, which takes
`OuterExpansionStatement` at two universe levels and
`ExternalTraceStatement` as hypotheses. The theorem `classicalComparison`
applies it to `outerExpansion` (twice) from
`Langlands.Endoscopy.Generic.OuterExpansionProof` and to `externalTrace`
from `Langlands.Endoscopy.Generic.ExternalTraceProof`.

## Product data

For two packets the first assertion follows from
`Langlands.admissibleExternalTensor`, applied to each pair of members. It
gives admissibility of the external tensor product, and irreducibility
from the irreducibility of the two members.

## The averaged regular test

Write \(c_+\) and \(c_-\) for the automorphisms of the product that act by
the involution of the first factor, resp. the second factor, and by the
identity on the other one. The new source expansion is
`averagedExpansion T.A U.c τ`. The new target expansion averages `T.B`
first by \(c_+\) with \(σ\) and then by \(c_-\) with \(ρ\). The first
component of `OuterExpansionStatement` shows that each of these
expansions still `Expands` the same character family. The second
average needs the compatibility of \(c_-\) and \(ρ\) with the once
averaged expansion. This is the helper `secondCompatibility`. Pullback by
\(c_-\) commutes with averaging over \(c_+\) by evaluation on points, so
the chart condition survives. The Fourier transform and the regular
distributions are unchanged by the average, so the other conditions
survive too.

The new matching relation \(M\) relates \(P_{U.c}x\) and the product
average of \(y\) whenever `averagedMatching` relates \(x\) and \(y\).
The four conditions of `Transfers` for the new expansions follow from
those of `T`. The new charts are the averages of the old ones, so
eventual matching of the new charts follows from eventual matching of
the old ones. The Lie algebra relation, the Fourier transforms and the
regular distributions are unchanged, which gives the other three
conditions. The remaining fields of the regular test, among them the
linear independence and the Whittaker identities for the coefficients,
pass unchanged to the new regular test because averaging keeps the
regular distributions, the Fourier transforms and the coefficients.

## Realization of a matched pair

Let \(x\) and \(y\) be matched by `averagedMatching`. The connected test
is the lift `U.lift` of \(P_{U.c}x\), which reads the characters of
\(P_{U.c}x\) by `Coordinates.reads`. Expand \(y\) as a finite sum of
products \(\sum_b u_b\otimes v_b\) by
`SchwartzBruhat.exists_tensor_expansion`. The helper `expandAverage`
shows by a direct computation that the product average of \(y\) is
\(\sum_b P_{V.c}u_b\otimes P_{W.c}v_b\).

The helper `extendSum` shows that `productTest` of such a sum is the sum
of the spectral tensors of the zero extensions of the factors. In the
identity components this follows from `Coordinates.eval`. Off them both
sides vanish because the lifted tests vanish off the identity component.
With these component tests the matching hypothesis is exactly
`MatchesSum`. The fiber identities for the factors hold by
`Coordinates.reads` for \(V\) and \(W\), since the factors are averages.
Finally `ExternalTraceStatement`, applied to the expansion of the
product average with the measures `D.pos.μ` and `D.neg.μ`, computes every
external character of the product test. These data form the
`Comparison`.
