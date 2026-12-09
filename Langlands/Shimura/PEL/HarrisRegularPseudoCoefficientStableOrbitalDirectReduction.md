# The regular stable orbital formula for Harris pseudo-coefficients

`HarrisRegularPseudoCoefficientStableOrbitalDirectReductionStatement` derives
`HarrisRegularPseudoCoefficientStableOrbitalStatement` from three steps in the
regular case of Kottwitz's Lemma 3.1. It applies to each centrally covariant test
function with the signed pseudo-coefficient traces of a packet member.

- `HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement` gives the ordinary
  orbital calculation in the first paragraph of the proof on p. 659. At a
  regular nonelliptic point the ordinary integral is zero. At a regular elliptic
  point it is \(s\Theta(\gamma^{-1})\) divided by the real slice centralizer mass,
  where \(s=(-1)^{n-1}\) and \(\Theta\) is the character of the chosen packet member.
- `HarrisRegularEllipticCentralizerVolumeStatement` gives the common volume
  factor used when Kottwitz passes to the stable sum. At the trace-density scale
  of `StableClassMeasures`, the real slice centralizer mass of each ordinary
  representative equals the compact slice centralizer mass.
- `HarrisRegularEllipticCharacterSumStatement` combines Kottwitz's passage from
  the ordinary representatives to the packet character sum with the application
  of Harish-Chandra's character formula. In the Library's normalization the
  sum of the inverse-point character values over the representatives is
  \(s\,\operatorname{tr}\xi(\gamma)\), where \(\xi\) is the coefficient representation.

## Proof

`harrisRegularPseudoCoefficientStableOrbitalDirectReduction` applies the ordinary
orbital premise to the given test function. The tempered trace condition is the
first clause of `HasSignedPseudoCoefficientTraces`. Stable conjugacy preserves
regularity and ellipticity, so off the elliptic locus each term of
`stableOrbitalIntegral` vanishes.

On the elliptic locus the regular centralizer signs are one. The volume
comparison puts each term over the compact centralizer mass. Factoring out that
denominator and \(s\) leaves the character sum, which supplies the coefficient
trace and a second factor of \(s\). The identity \(s^2=1\) and the regular compact
form sign \(1\) give the elliptic equality of `HasRegularStableOrbitalValues`.

## Source

R. E. Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, Inventiones Mathematicae **108** (1992), 653–665, proof of
Lemma 3.1, printed p. 659 (PDF p. 7). The three premises express the
ordinary calculation, common volume factor, and character calculation in
the Library's Harris group and measure normalization.
[Original article](https://doi.org/10.1007/BF02100620)

The retained source is `kottwitz-1992-lambda-adic-simple-shimura` with SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
