# Reduction to the two noncentral assertions

`NoncentralReductionStatement` gives a sufficient criterion for the conclusions of
James Arthur, *A stable trace formula II. Global descent formulas*,
Proposition 2.1, pp. 18–25, and the resulting reduction to the central
cases. It has an additional local interpolation hypothesis on exceptional
transfers. The coefficient families are from a single solution of the
recursion in *A stable trace formula I*, §7. All coordinates use the
extended bases, including coordinates outside the ordinary elliptic and
stable elliptic subsets.

## Hypotheses

Fix a number field, a finite place set \(S\), central data on \(G\),
and an extension \(H\to G\) with simply connected derived group.
The central torus on \(H\) is the preimage torus and the character is
pulled back. The statement takes as inputs the following data.

* The system of coefficient settings, their test spaces and bases, and
  the extension comparison data of `EllipticTransport` and
  `ZExtensionReduction`. The trace expansions, kernel and weighted
  identities and extraction on the other Levi pairs are required by
  `HasTraceSystem`. `InvariantLeviTransportStatement` and
  `DescendantDimensionStatement` are named premises.
* The smaller cases for \(G\) as on II, p. 15. The derived dimensions
  agree along the extension. The strictly smaller cases upstairs are
  covered downstairs. Only those cases are needed for the rational
  noncentral calculation.
* The test projection and transfer data of `CharacterReduction` on \(H\),
  with `ProjectionData`. This includes coverage of auxiliary cases,
  the invariant integral (2.5), bounded local variation by liftable tests
  and `ExceptionalCuts`. The latter asks for another paired family
  preserving the stable evaluations and killing the nonstable ones on
  prescribed locally finite rows of the exceptional quasi-split auxiliary.
  The prescriptions are made independently for the plain and fixed-character
  settings. This simultaneous version of the test support condition
  preceding (2.10) is an extra analytic input. The Haar measures satisfy the
  counting-measure quotient normalization of `CentralPeriod.LiftVolume`.
  The place and level restrictions enter through these hypotheses and
  the measured systems. The statement is at a fixed \(S\).
* The portions of Theorem 1.1 used in the implication, on \(H\) with
  trivial central data, taken as already established as in the premise of
  Proposition 2.1. For every
  admissible extended ordinary elliptic index there is a measured system
  realizing (1.8), with the ordinary descent measures and the original
  levels. For quasi-split \(H\) the final vanishing assertion of
  Theorem 1.1 holds on admissible noncentral extended elliptic indices
  outside the stable elliptic subset. Formula (1.9) is not needed here.

## The exceptional auxiliary

For example, for a quaternion division algebra \(D\) and
\(\mathrm{GL}_1(D)\to\mathrm{PGL}_1(D)\), the principal auxiliary
upstairs can be \(\mathrm{GL}_2\) with trivial torus before projection.
The scalar kernel is positive-dimensional. Pullback from the quasi-split
form \(\mathrm{PGL}_2\) would give a torus containing that kernel,
so such a presentation cannot account for the plain auxiliary.
`ExceptionalPeriod` compares the stable sums by replacing the paired
tests on residual support. It uses neither a pullback presentation for
the plain auxiliary nor Global Theorem 1 for that auxiliary. For
quasi-split \(H\) the exceptional interpolation condition is vacuous.

## Conclusion

For every admissible noncentral index of \(\Gamma^{\mathcal E}_{\rm ell}\)
one has \(a^{G,\mathcal E}_{\rm ell}=a^G_{\rm ell}\). For quasi-split
\(G\), \(b^G_{\rm ell}\) vanishes on the admissible noncentral part of
\(\Delta^{\mathcal E}_{\rm ell}\setminus\Delta_{\rm ell}\).
Centrality is tested in the specified quotient. The full comparison
for this coefficient family is then equivalent to its two central cases.
The implication leaves the construction of the data, including simultaneous
interpolation, eventual validity of the hypotheses, and Theorem 1.1 itself
separate.
