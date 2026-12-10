# Induction presentations of unitary tempered representations

`Langlands.RealReductive.UnitaryTemperedEmbeddingStatement` is the globally unitary
part of `TemperedEmbeddingStatement`. For the full real points of a connected
reductive group it takes an irreducible Hilbert representation, unitary on the
whole group and tempered on the zero group. It supplies a cuspidal parabolic
pair, an inducing representation of its zero Levi, an imaginary exponent, and
a complex-linear isometric equivalence intertwining the given representation
with the normalized induction.

The inducing representation satisfies `IsFineBasicData`. Its singular
limit-of-discrete-series parameters are tested against the real Weyl group
of the full zero Levi, which can be disconnected. The discrete series
branch has regular parameters. This is the nondegeneracy condition of
Knapp–Zuckerman, Part II, §12, printed p. 473, used for the basic data by
Clozel–Delorme on printed p. 194.

Clozel and Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
Lie réductifs. II* (1990), Introduction, printed pp. 193–194, and §2.1,
printed p. 198, give the existence assertion for the real points of a
connected reductive group. The induction is realized on the Hilbert completion
of the smooth compact picture in §1.3, printed p. 198.
[Clozel–Delorme 1990](https://www.numdam.org/articles/10.24033/asens.1602/)
