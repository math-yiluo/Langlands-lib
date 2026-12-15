# Orbital vanishing for the Harris norm-one coefficient and compact tests

`harrisNormOneCoefficientOrbitalVanishing` proves
`HarrisNormOneCoefficientOrbitalVanishingStatement` for the supplied data
`D` and signature charts `C`. On $G_1=\{|\nu|=1\}$ fix the normalized
inverse coefficient $b(g)=d\langle x,P_0(g^{-1})x\rangle$. Suppose that
$t$ times its character pairing plus a finite sum of pairings of centrally
covariant tests vanishes for every regular character function of every
tempered representation with central character $\chi^{-1}$. Then the same
linear combination of orbital integrals vanishes at `normalized σ γ` for
every regular semisimple $\gamma$ and every supplied `OrbitalMeasures`.

## Proof

The proof uses `D.finite_rat` to form `harrisSimilitude D C`. It specializes
`discreteSeriesCoefficientOrbitalDensityRankOne` at universes `w, w, h, h`,
so the discrete series and the tempered representations both have Hilbert
spaces in universe `h`. This supplies the premise of
`Bridge.harrisNormOneCoefficientOrbitalVanishingReduction`.

The reduction uses `harrisSimilitudeSplitRankOne` for the rank bound and
`normOneZeroGroupEquiv` to transport the Haar measure and coefficient.
It combines the finitely many tests into one test, transfers the character
hypothesis and applies orbital density. The orbital integral on the
real reductive side then gives the required sum of individual orbital
integrals with the original quotient measure. No restriction to the
identity component of $G_1$ is needed.

The analytic model is James Arthur, *Harmonic analysis of invariant
distributions* (1978), Example on printed p. 384 and Theorem 2 with its
Corollary (a) on printed p. 388. The example gives regular orbital integrals
as invariant tempered distributions. The corollary explains why vanishing
against tempered characters suffices. The Lean proof uses the rank-one
separation result through the stated coefficient theorem.
