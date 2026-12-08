# Minimal parabolic instances of the holomorphic family statements

`GLRealMinimalHolomorphicFamilyStatement` and
`GLComplexMinimalHolomorphicFamilyStatement` state holomorphic lifting
and holomorphic Schwartz preimages for \(\mathrm{GL}_r(\mathbb R)\) and
\(\mathrm{GL}_r(\mathbb C)\), with the identity covering and the matrix
Lie group charts. A minimal parabolic has maximal abelian split part in
the noncompact Lie directions. Its inducing group is compact, so the
statements take any continuous finite-dimensional irreducible complex
representation, which admits an invariant Hilbert norm.

`KPRealPlaceMinimalHolomorphicFamilyStatement` uses the real-place
component of the adelic Kazhdan–Patterson cover
`KPEisensteinContinuationStatement` with \(n=2\). At the selected real
place \(w\), the Steinberg kernel map sends each torus defect to the
inverse of the degree-two Weil Hilbert symbol, as required by the
real-place case of the adelic coefficient condition. The map
`kpRealPlaceProjection` includes the identification of the real
completion with \(\mathbb R\). For the local topology in the hypothesis,
`isFiniteCentralCover_kpRealPlaceProjection` identifies the result as a
finite central covering. The inducing representation is genuine in the
sense that the central kernel acts by a specified faithful scalar
character. The lifting statement uses any compatible smooth charts on
the covering group.

The linear family results are Bernstein–Krötz, *Smooth Fréchet
globalizations of Harish-Chandra modules*, Israel J. Math. 199 (2014),
45–111, Theorems 11.6 and 11.7, p. 49 of
[arXiv:0812.1684v3](https://arxiv.org/abs/0812.1684v3). The
Kazhdan–Patterson instance states the corresponding finite-cover
extension in the setting of Kazhdan and Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §§0.1–0.2, pp. 38–42 and 49–51, for the
local and adelic coverings, and §1.6, pp. 100–101, for the real double
cover. [Metaplectic forms](https://doi.org/10.1007/BF02698770)
