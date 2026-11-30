# Twisted tempered orbital density for cyclic base change of `GL_n`

The module `Langlands.BaseChange.TwistedTemperedOrbitalDensity` proves

`twistedTemperedOrbitalDensity : TwistedTemperedOrbitalDensityStatement.{u, v, uW}`.

Let `F` be a nonarchimedean local field of characteristic zero, `E` a field that is a cyclic
`F`-algebra with generator σ of order `l` (`IsCyclicAlgebra σ l`), with its module topology,
and `n > 0`. Let `φ` be a Schwartz–Bruhat function on `GL_n(E)` and `μ` a Haar measure.
Suppose the twisted trace `twistedDistribution μ π hπ A φ` vanishes for every irreducible
admissible tempered representation `π` of `GL_n(E)` on a complex vector space in `Type uW`
and every `SigmaIntertwiner` `A` of `π`. Then the σ-orbital integral of `φ` vanishes at
every σ-regular element, for every right Haar measure on its σ-centralizer and every
compatible quotient measure. This is Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1, Proposition 2.7 (printed
pp. 15–17), in characteristic zero. The exact hypotheses and conventions are those of
[TwistedTemperedOrbitalDensityStatement](TwistedTemperedOrbitalDensityStatement.md).

## Proof

The theorem is `twistedTemperedOrbitalDensity_of_localization_of_descent` of
[TwistedTemperedOrbitalDensityReduction](TwistedTemperedOrbitalDensityReduction.md) applied
to two Library theorems:

- `Langlands.TraceFormula.generalLinearWeilAdelicLocalization`
  (`Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationProof`), the comparison of the
  adelic points of `Res_{L/K} GL_n` with `GL_n` of the adeles of `L`, place by place, used
  at universe level `0`;
- `Langlands.BaseChange.twoBlockTwistedOrbitalDescent`
  (`Langlands.BaseChange.TwoBlockTwistedOrbitalDescent`), the pointwise descent of twisted
  orbital integrals to a two-block Levi subgroup (Henniart–Lemaire, *Changement de base et
  induction automorphe pour GLₙ en caractéristique non nulle* (2011), II.4.5 (1), printed
  p. 86).

The reduction is a strong induction on `n`. At a σ-elliptic element the orbital integral
vanishes by the global argument of
[SigmaEllipticTemperedOrbitalVanishing](../TraceFormula/SigmaEllipticTemperedOrbitalVanishing.md):
the cyclic extension is globalized, and the rational elliptic twisted trace formula is
applied to a global test function with three distinguished finite places
([CyclicEllipticDetection](../TraceFormula/CyclicEllipticDetection.md)). At the place `p₀`
where the global extension completes to `E/F`, its factor is the transported `φ`. Above a
first split place `p₁`, one upper factor has vanishing constant terms; it gives the
vanishing of the radical integrals that the trace formula requires. At a second split place `p₂`, the factors are compact
open cutoffs taking only the values `0` and `1`; they isolate the contributing rational
σ-elliptic class, so that a single elliptic geometric term remains.
At a σ-regular element that is not σ-elliptic, two-block descent expresses the orbital
integral through a Levi twisted orbital integral of the normalized twisted constant term,
and the induction hypothesis applies to both blocks
([LeviTwistedTemperedOrbitalDensity](LeviTwistedTemperedOrbitalDensity.md),
[ProperInducedTraceBridge](ProperInducedTraceBridge.md)). Both cases use
`twistedDistribution_eq_zero_of_tempered`
([TwistedTemperedTraceVanishing](TwistedTemperedTraceVanishing.md)), which extends the
vanishing of the twisted traces of `φ` from irreducible tempered representations to all
irreducible admissible ones.
