# HarrisNormOneCoefficientOrbitalVanishingReductionStatement

`Langlands.RealReductive.Bridge.HarrisNormOneCoefficientOrbitalVanishingReductionStatement D C`
is the implication

\[
  \text{S13.4 in split rank at most one, for } \texttt{harrisSimilitude D C}
  \ \Longrightarrow\
  \texttt{HarrisNormOneCoefficientOrbitalVanishingStatement D C}
\]

for a central simple algebra with involution of the second kind `D` over
the CM extension \(F/E\) and Harris signature charts `C`:

- `DiscreteSeriesCoefficientOrbitalDensityRankOneStatement (harrisSimilitude D C)`
  ([its page](../DiscreteSeriesCoefficientOrbitalDensityRankOneStatement.md)):
  if every θ-stable Cartan subalgebra has split rank at most one modulo the
  central split Lie algebra, then the regular orbital density statement for
  discrete-series coefficients
  ([`DiscreteSeriesCoefficientOrbitalDensityStatement`](../DiscreteSeriesCoefficientOrbitalDensityStatement.md),
  S13.4 of the design note `notes/representation/real-reductive-groups-design.md`)
  holds. Here it is applied to `harrisSimilitude D C`, the real points
  `D.rationalInvolution.Points ℝ` of the similitude group of the unitary data
  `D` (Kottwitz 1992, §1, printed pp. 654–655), as a linear real reductive group
  (module `Langlands.Representation.RealReductive.Instances.Similitude`).
  For a function \(f=\varphi|_{{}^0G}+c\,b\) on \({}^0G\), with \(\varphi\) a
  compact test modulo the split component and \(b\) a normalized inverse
  coefficient of a discrete series, it says that if the pairings of \(f\) with
  the regular character functions of all tempered representations of the
  given compact central character vanish, then so do the regular orbital
  integrals of \(f\).
- `Langlands.Shimura.KottwitzReal.HarrisNormOneCoefficientOrbitalVanishingStatement D C`
  ([its page](../../../Shimura/PEL/HarrisNormOneCoefficientOrbitalVanishing.md)):
  the same conclusion on the norm-one group \(G_1\) for a finite combination
  \(t\,b+\sum_f a_f f\) of a normalized inverse coefficient \(b\) of a discrete
  series `RealRepresentation` with central character \(\chi^{-1}\) and of
  restrictions to \(G_1\) of centrally covariant compact tests \(f\), with
  respect to all tempered `RealRepresentation`s and their regular character
  functions.

The two statements use the same universe `h` for the Hilbert spaces of the
representations: `w` is the universe of the algebra `A`, which is also that of
the ambient algebra and of the points of `harrisSimilitude D C`, and `h` is the
universe of both the discrete-series and the tempered representations. The
module states the implication and does not prove it.

## Origin

Both statements are forms of Arthur's corollary to his Theorem 2 (Arthur,
*Harmonic analysis of invariant distributions*, 1978, printed p. 388): a
Schwartz function on \(G\) whose pairings with all tempered characters vanish
has vanishing regular orbital integrals. The general statement is formulated
on \({}^0G\) for a linear real reductive group and the Harris statement on
\(G_1\) for the Harris unitary similitude group. The reduction compares the two
settings:

- \(G_1\) is identified with \({}^0G\) of `harrisSimilitude D C` by the
  topological group isomorphism `normOneZeroGroupEquiv`;
- the group `harrisSimilitude D C` has split rank at most one (theorem
  `harrisSimilitudeSplitRankOne`), so the split-rank hypothesis of the rank-one
  statement holds;
- the compact tests, the coefficient \(b\), the central characters and the
  discrete-series and tempered conditions are transported along that
  identification.

The statement isolates this comparison from the analytic input, the rank-one
form of S13.4.
