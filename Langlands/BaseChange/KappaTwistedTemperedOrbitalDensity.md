# Tempered `κ`-twisted traces detect regular `κ`-orbital integrals

`Langlands.BaseChange.kappaTwistedTemperedOrbitalDensity` proves
`KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}`. The base field, extension field
and representation carriers have independent universes. If all irreducible admissible
tempered `κ`-twisted traces of `φ` vanish, its `κ`-orbital integral vanishes at every
regular semisimple element for every compatible quotient measure.
[Statement and conventions](KappaTwistedTemperedOrbitalDensityStatement.md)

The Lean proof applies `kappaTwistedTemperedOrbitalDensity_of_inputs` with both of its
representation universe parameters set to `uW`. Its four arguments implement the
following steps. [Density reduction](KappaTwistedTemperedOrbitalDensityReduction.md)

1. `kappaTwistedTemperedTraceVanishing` uses the Langlands classification to extend
   vanishing from the tempered irreducible traces to all irreducible admissible traces.
   The reduction supplies `κ ^ d = 1` from the norm-kernel hypothesis and obtains
   `d ∣ n` in the case of a nonzero orbital integral.
   [Trace vanishing](KappaTwistedTemperedTraceVanishing.md)
2. A nonzero `κ`-orbital integral forces `κ ∘ det` to be trivial on the centralizer.
   `kappaTrivialCentralizerRestriction` then gives `n = m * d` and conjugates the
   regular element into the image of `GL_m(E)` under restriction of scalars. The
   reduction transports the compatible measures under conjugation. The orbital
   integral is multiplied by a nonzero character value.
   [Centralizer restriction](KappaTrivialCentralizerRestrictionProof.md)
3. `kappaRestrictionOrbitalLocalNonvanishing` extends the resulting nonvanishing to
   an open neighborhood in `GL_m(E)`. The restrictions of all its points are
   regular semisimple and have nonzero `κ`-orbital integrals for every compatible
   quotient measure. [Local nonvanishing](KappaRestrictionOrbitalLocalNonvanishingProof.md)
4. `kappaRestrictionOrbitalDetection` rules out such a neighborhood when all
   irreducible admissible traces vanish. Its proof globalizes the cyclic extension
   and `κ`, uses a cuspidal test at one unramified inert place and ellipticity at
   another, and applies the simple weighted trace formula on `GL_n` with the
   global determinant character. [Global detection](KappaRestrictionOrbitalDetectionProof.md)

This implements the adaptation of Deligne–Kazhdan–Vignéras, Appendix A.2, indicated
by Waldspurger in *Sur les intégrales orbitales tordues pour les groupes linéaires :
un lemme fondamental*, Lemme III.1, pp. 858–859.
