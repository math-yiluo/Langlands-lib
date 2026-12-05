# Ordinary orbital integrals and the regular Harris model

`HarrisRegularPseudoCoefficientModelReductionStatement` gives sufficient
conditions for `HarrisRegularPseudoCoefficientModelStatement`. The implication
applies to the same Harris signature charts, irreducible coefficient
representation, and real group as the target. Its analytic and measure
inputs are the following propositions.

- `HarrisDiscreteSeriesPseudoCoefficientStatement` supplies a test function
  whose traces on tempered representations with the inverse central character
  are one at the chosen discrete series and zero away from its equivalence
  class.
- `HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement` applies to a
  centrally covariant test function with this trace prescription multiplied by
  \(s=(-1)^{n-1}\). It supplies a regular character function \(\Theta\) for the
  chosen discrete series. For every supplied `OrbitalMeasures` at a regular
  point, it gives ordinary orbital value zero off the elliptic locus and
  \(s\Theta(\gamma^{-1})/\operatorname{vol}(I_{\gamma,1})\) on the elliptic
  locus. Here the denominator is the mass of the real slice centralizer for
  that `OrbitalMeasures`.
- `HarrisRegularEllipticCentralizerVolumeStatement` identifies the real
  centralizer mass of each ordinary representative with the definite
  centralizer mass of the stable class. Both measures are taken at the trace
  density specified by `StableClassMeasures`.
- `HarrisRegularEllipticCharacterSumStatement` evaluates the sum of
  \(\Theta(\gamma_i^{-1})\) over the ordinary representatives in
  `StableClassMeasures` as \(s\,\operatorname{tr}\xi(\gamma)\), where \(\xi\)
  is the coefficient representation. The character is that of a packet
  member, and the sum uses the real group in the Harris model.

`RealRepresentation.IsRegularCharacterFunction` specifies the representative
of the trace character used by both analytic inputs. The function is continuous
on the regular locus and covariant by the inverse central character.
Integrating it against a test function on the norm-one group gives the existing
`RealRepresentation.HasTrace` value.

## Proof

The regularity condition makes each root multiplicity at most one. The
quasi-split exponent in `compactFormSign` therefore vanishes, since each
multiplicity divided by two is zero in \(\mathbb N\). The extra signature
term in `centralizerSign` also vanishes, since each multiplicity minus one is
zero in \(\mathbb N\). Both signs are one.

`harrisRegularPseudoCoefficientModelReduction` takes the unsigned witness at
the packet member and scales it by \(s\) using `RealRepresentation.HasTrace.const_smul`.
It then applies `exists_centrallyCovariant_average`, using continuity of the
coefficient central character, to preserve the signed trace prescription. The
ordinary orbital input applies to this averaged function and supplies a single
character and a formula valid at all regular points.

Each ordinary representative of a regular stable class is regular and has the
ellipticity of the given point. In the nonelliptic case every summand in
`stableOrbitalIntegral` vanishes. In the elliptic case the ordinary formula
and the volume premise give a common compact centralizer denominator, and the
regular centralizer signs are one. Factoring out the denominator and \(s\)
leaves the sum from the character premise. This contributes the second factor
of \(s\), and \(s^2=1\) gives the coefficient trace divided by the compact
centralizer mass. The regular compact form sign is one, so this is precisely
the value required by `HasRegularStableOrbitalValues`.

## Sources

The ordinary value with inverse character and the subsequent character sum
come from the proof of Lemma 3.1 in R. E. Kottwitz, *On the
\(\ell\)-adic representations associated to some simple Shimura varieties*,
Inventiones Mathematicae **108** (1992), p. 659. The two analytic premises
formulate those steps for the Library's real representations, test functions,
and measures. The volume premise formulates the comparison for the common
trace density used by the Library. [Original article](https://doi.org/10.1007/BF02100620)

The unsigned input formulates the trace prescription from L. Clozel and
P. Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de Lie
réductifs. II*, Annales Scientifiques de l'École Normale Supérieure **23**
(1990), §5.2, Corollaire, p. 213. The notion of basic representations used in
that prescription is given in §2.1, p. 198. [Original article](https://www.numdam.org/item/ASENS_1990_4_23_2_193_0/)
