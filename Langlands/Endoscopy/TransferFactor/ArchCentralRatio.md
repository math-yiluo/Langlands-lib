# Detecting central cancellation on one linked orbital

Assume `Coordinates.Weighted` from [ArchCentralFixed](ArchCentralFixed.md)
for the same two tests and all their corresponding central translates.
An `Observation` fixes an admissible triple, a linked rational conorm,
target orbital data and a point \(x\) of the positive twisted centre
where the special integral is nonzero. Write \(F(y)\) and \(H(y)\) for
these special and stable integrals at the corresponding translates and
\(R(y)=H(y)/F(y)\) where \(F(y)\ne 0\).

`Observation.matchesTranslates_iff_twoSamples` gives a criterion for
matching at **all** translates and **all** linked conorms using this
single observation. It assumes `OrbitalAverage.Inputs`, connected
reductivity, quasi-semisimplicity at the identity, `SplitRegular`, the two
test function hypotheses, and a set \(S\) spanning the real logarithmic
space `fixedSpace θ`. For each \(X\in S\), choose a positive
\(\varepsilon_X\). The criterion `TwoSamples` is that such choices exist
with the following properties for both \(p=2\) and \(p=3\).
For \(z=\operatorname{flow}(X,\varepsilon_X\log p)\), require

\[
   F(xz)\ne0,\qquad R(xz)/R(x)\ \text{is a root of unity}.
\]

In particular the scale is common to the two tests in one direction.
There is no bound on the orders. When `Observation` is empty, the weighted
identity gives simultaneous matching directly since all the relevant
integrals vanish.

## Argument

This criterion combines orbital properness, connectedness and the
two-logarithm density argument of [ArchCentralPrimes](ArchCentralPrimes.md).

1. `stable_shift` proves continuity and compact support of the stable
   integral as a function of the shift. `chart_mul` puts it in the diagonal
   chart. The proper map from the positive centre times the homogeneous
   space to the adelic group controls supports, so `parametric` from
   [ArchCentralRigidity](ArchCentralRigidity.md) applies. Composing with
   the central isomorphism gives continuity of \(H\). The corresponding
   special result gives continuity of \(F\).
2. The weighted identity says that \(R(y)\) equals the product character
   \(a(y)\) wherever \(F(y)\ne0\). This holds near \(x\), giving continuity
   of \(a\) at \(x\). Translation to the identity and multiplicativity give
   `continuous_multiplier`. No continuity of the individual factors is
   assumed.
3. Simultaneous matching forces \(a=1\) by `trivial_of_fixing`, since
   \(aF=F\), \(F(x)\ne0\), and the positive twisted centre is connected.
   Then any sufficiently small positive scale in a given direction works
   by continuity of \(F\) and of the flow.
4. Conversely each tested quotient is \(a(z)\). Apply `trivial_of_two_primes`
   to the continuous character
   \(t\mapsto a(\operatorname{flow}(X,\varepsilon_X t))\).
   Its values at the two logarithms have finite order, so it is trivial.
   Rescaling and induction on the real span give \(a=1\) on the whole
   centre. The weighted identity now gives simultaneous matching.

`averaged_of_twoSamples` derives the weighted identity from `OrbitalPieces`
and applies this criterion before averaging with the given measures.
Alternatively, `matchesTranslates_iff_uniformizers` assumes a split
presentation of an affine twisted split component and a continuous adelic
character trivial on rational points restricting to \(a\). It combines the
same nonvanishing argument with
[ArchCentralUniformizer](ArchCentralUniformizer.md), testing the products
of uniformizer classes above 2 and 3 with their valuation multiplicities.
Neither the adelic character nor a nonzero observation is constructed here.
