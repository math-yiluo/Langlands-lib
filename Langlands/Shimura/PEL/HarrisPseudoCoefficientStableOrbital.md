# Kottwitz's Lemma 3.1 for the Harris similitude group

`Langlands.Shimura.KottwitzReal.harrisPseudoCoefficientStableOrbital` proves
`HarrisPseudoCoefficientStableOrbitalStatement` from `HarrisKottwitzRealInputs`.
For an irreducible finite-dimensional coefficient with central character
\(\chi\), fix a Haar measure on the norm-one group and a packet member.
The result applies to every centrally covariant test function \(f\) with
the prescribed signed pseudo-coefficient traces for that member.

For every semisimple \(\gamma\) and every compatible choice \(M\) of
stable-class measures, each descended orbital integrand is integrable.
The signed stable orbital integral vanishes off the elliptic locus.
At an elliptic point with ellipticity witness \(e\), its value is
\[
  \operatorname{compactFormSign}(\gamma)\,
  \frac{\operatorname{Tr}(\xi(\gamma))}
       {\operatorname{vol}(M.\mathrm{compactForm}(e))},
\]
where \(\xi\) is the complex coefficient representation and the volume
is the total mass of the indicated compact-form measure.

## Proof

The proof applies `harrisPseudoCoefficientStableOrbitalReduction` to
three theorems with the same orbital integrals and sign conventions.

1. `harrisRegularPseudoCoefficientStableOrbital` uses the packet,
   covariance and trace hypotheses to give both formulas at regular
   semisimple points.
2. `harrisStableOrbitalEllipticLimit` takes these regular values as input.
   Along regular elliptic approximations the stable integrals multiplied
   by the compact-form volumes are coefficient traces. Shelstad's limit
   formula and continuity of the trace give the signed formula above
   at every semisimple elliptic point.
3. `harrisStableOrbitalNonEllipticVanishing` needs only the vanishing
   extracted from the regular values by
   `HasRegularStableOrbitalValues.nonEllipticVanishing`. It extends that
   vanishing to semisimple non-elliptic points by deformation and dominated
   convergence for ordinary orbital integrals, then sums over the stable class.

The reduction combines the two pointwise conclusions using
`hasStableOrbitalValues_of_hasStableOrbitalValuesAt`. This step supplies
integrability separately by applying `integrable_orbitalTest_of_isSemisimple`
to each semisimple representative in \(M\).

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), Lemma 3.1 and its proof,
  p. 659.
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15
  (1983), §2.9, Lemma 2.9.3, p. 2.20, for the elliptic limit.
