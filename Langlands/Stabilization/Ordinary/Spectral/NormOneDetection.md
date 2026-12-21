# Detection by ordinary norm-one Hecke tests

`NormOneDetectionStatement` states an analytic ingredient for the independence
argument in Arthur, *A stable trace formula* III, §9, pp. 131–132. The
particular test criterion comes from `HasTranslatedSquares` in
`Langlands.Stabilization.Ordinary.Spectral.UnitaryIndependence`. Arthur
uses independence there without stating this auxiliary proposition.

Let \(F\) be a number field and \(G\) an affine group scheme over \(F\),
locally of finite type and smooth of relative dimension \(d\). Put
\(H=G(\mathbb A_F)^1\), the joint kernel of the adelic character norms.
Fix `TestCompacts` \(D\), consisting of a compact subgroup at infinity and
a compact open subgroup at the finite places, and a Haar measure \(m\) on
\(H\). The proposition says that for **each** irreducible unitary class
\(\pi\) of \(H\) there is \(f\in D.\mathrm{normOne}\) such that

\[
 \int_H f(x)\pi(x)\,dm(x)\ne 0
\]

as an operator on the irreducible model. Here \(D.\mathrm{normOne}\) is
the range of restriction from the ordinary ambient Hecke space. Both
archimedean type bounds and the finite level inside the chosen compact
open subgroup may depend on the test.

The expected mechanism is to detect a nonzero matrix coefficient near the
identity with a smooth compactly supported bump restricted to \(H\), then
retain a nonzero pairing after averaging on both sides by finite sums of
compact-group matrix coefficients approximating the identity. This explains
why one allows the type bounds to vary. The statement does not prescribe
the construction, assume traceability, or require a nonzero trace. This
file states the proposition without proving it.
