# Removing poles by Plancherel and adjointness

AGIKMS v3, §1.7, p. 25 cites Arthur, Proposition 2.3.1 and Mok,
Proposition 3.3.1 for regularity at zero. This module gives a conditional
one-variable criterion for the specialization used in Theorem 1.8.1.
Arthur (2013), §2.3, pp. 82–83, (2.3.8)–(2.3.10) gives the normalization,
multiplicativity and adjoint law in his setting under his induction
hypotheses. Taking the last parabolic equal to the first in that
multiplicativity law motivates the opposite-direction product here.

`SameLeviFamily.PlancherelOn` assumes the unnormalized composition equals
the product of the two normalizers times the identity on a dense open set.
AGIKMS §2.3 deals with decompositions having additive inversion spaces and
does not supply this reverse composition. The dense open set of the Plancherel
identity can miss the entire set on which adjointness is known.

Write \(A(z),B(z)\) for the two unnormalized operators in opposite
directions on fixed vector spaces, with respective scalar normalizers
\(r(z),t(z)\). `CompactTesting.MeromorphicVectors` requires a finite
expansion of each output in fixed vectors, with coefficients meromorphic
at zero and equality on a punctured neighborhood. `test` pairs this with
any family of linear forms meromorphic on each fixed vector. Applying
it twice shows that \(\ell(B(z)A(z)x)\) is meromorphic at zero for
fixed \(x,\ell\). `product` uses the identity theorem to carry the
equation \(B(z)A(z)x=t(z)r(z)x\) from an accumulating set to the punctured
germ for each such scalar test.

`AdjointTests` uses linear maps \(e,f\) of the source and target into
complex inner product spaces. On some set accumulating at zero it
requires \(|t(z)|=|r(z)|\) and
\[
   \langle f A(z)x,f y\rangle=\langle e x,e B(z)y\rangle
\]
for all \(x,y\). With \(y=A(z)x\), the continued scalar identity for
\(\ell(v)=\langle e x,e v\rangle\) gives
\(\|f A(z)x\|^2=|r(z)|^2\|e x\|^2\) there sufficiently near zero.
`AdjointTests.bounded` applies Cauchy–Schwarz to test the normalized
output against \(f y\). Injectivity of \(f\) makes these tests separating.
Where \(r(z)=0\) the totalized reciprocal gives zero and still satisfies
the bound. This argument needs no claim of invertibility at a zero.

`SameLeviFamily.PlancherelOn.product` conjugates the given dense open
comparison into the compact pictures and obtains an accumulating set.
`SameLeviFamily.exists_normalizedValue_of_adjoint` assumes regular
actions in these pictures, a meromorphic family of entries, normalizers
meromorphic at zero, the Plancherel comparison, injective linear models
and `AdjointTests` for each pair. It uses the bounded tests to obtain an
`IsNormalizedValue` witness at zero.

`SameLeviFamily.exists_normalizedValue_unramified` derives the picture
and action conditions for unramified twists along a curve with coordinates
analytic at zero from `LeviParabolic.HeightData` for each parabolic.
The Plancherel, adjointness and scalar comparisons for particular
measures, groups and normalizing factors remain hypotheses.
