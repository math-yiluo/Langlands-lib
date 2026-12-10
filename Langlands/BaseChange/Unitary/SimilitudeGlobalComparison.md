# Global trace comparison and the regular local reduction for similitudes

`SimilitudeStableBaseChangeTraceComparison` states the comparison on the compact
quotients by rational points and positive diagonal scalar groups. For tensor
tests \(f\) and \(\phi\) with matching finite and archimedean factors, it uses the
integrated actions on those quotients and the action \(I_\sigma\) by pullback
under the cyclic generator. The identity is
\[
  \operatorname{tr}\bigl(R(\phi)I_\sigma\bigr)
  = \frac{1}{l\,\gcd(2,n,l)}\,\operatorname{tr}\bigl(r(f)\bigr).
\]
Here \(n\) is the degree of the division algebra and \(l\) is the degree of the
cyclic extension. The coefficient uses the ordinary and twisted geometric weights
from `SimilitudeStableBaseChangeGeometricComparison` and the scalar Jacobian
in the central averages. The ordinary and twisted obstruction averages in
(6.14), (6.17) and (6.22) give the twisted-to-ordinary weight ratio
\(1/\gcd(2,n,l)\). The cocentre index displayed in (6.21) is the reciprocal of
this ratio. See Clozel, *The fundamental lemma for stable base change*, Duke
Math. J. **61** (1990), (6.14)–(6.17), pp. 288–289, (6.20)–(6.22), p. 291,
and (6.23), p. 294.

The ordered norm preserves the norm-one sections of matching adelic points and
sends the upper positive diagonal scalar \(r\) to \(r^l\).
`SimilitudePositiveCentreNorm` records these properties. The norm-one assertion
uses the tower law for the adelic absolute values of rational characters. The
trace comparison takes `SimilitudeDiagonalHaarComparison` from the trace inputs.
It gives \((r\mapsto r^l)_*(dr/r)=l^{-1}\,dr/r\). With the Library's averaging
measures the pushforward has coefficient \(c_G/(l c_H)\), where \(c_G,c_H\)
are the two `decompositionHaarScalar` values. In the geometric comparison the
compatible norm-one disintegrations absorb the rescaling \(c_G/c_H\).
The resulting factor \(1/l\) combines with the ratio \(1/\gcd(2,n,l)\) of the
geometric weights.

`UnramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison` is the reduction
for the case where the quadratic coefficient algebra is a field. Its hypotheses
give the globalization, the regular finite tests and real projections, the simple
trace formula inputs, the rational fibre count and geometric comparison, and the
trace identity above. The local hypotheses are
`UnramifiedSimilitudeRegularUnitFundamentalLemma`,
`UnramifiedSimilitudeRegularElementaryMatching`,
`UnramifiedSimilitudeSphericalTraceReplacement` and `SimilitudeRegularDescentInputs`.
Its conclusion is `RegularStableMatching` for each `IsNormPair` in this field
case, using the same volume-one Haar measures and stable sums as
`UnramifiedSimilitudeRegularFundamentalLemma`.

`SimilitudeHyperspecialElementaryMatchingAtFixedLevels` states the passage from
elementary matching to the regular hyperspecial family at a pair of common
levels of bi-invariance. It uses `elementaryFunction` and `twistedElementaryFunction`
with the hyperspecials as their saturation levels and the corresponding
volume-one measures. The Levi intersections of the hyperspecials satisfy the
Frobenius and Lang conditions. For strict parameters the Levis are tori.
The contracting Iwahoris inside the hyperspecials have the same torus
intersections. At such an Iwahori the elementary support is the contracting
double coset. Saturating it under the hyperspecial yields the hyperspecial
support, and the normal core of the Iwahori inside the hyperspecial preserves
this support on both sides. The common upper level is preserved by the cyclic
generator. The elementary functions and the fixed-level argument follow
Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de
base stable*, Duke Math. J. **61** (1990), Proposition 3, pp. 520–522,
Proposition 5, p. 523, and pp. 528–529.

`SimilitudeFiniteSectorTraceReplacement` uses finite expansions of the two
projected traces with the outside local factors fixed. Each expansion uses the
same coefficients on all tests bi-invariant at its common level. The ordinary
terms use `Character.distribution`. The upper terms use `twistedDistribution`
for the restriction of a cyclic representation and its generator, normalized
to act as the identity on the hyperspecial fixed vectors in the irreducible
restriction. Apply `UnramifiedSimilitudeSphericalTraceReplacement` with the
trace comparison scalar absorbed into the ordinary coefficients. Its
hyperspecial elementary pairs are the same pairs used in matching. The fixed
finite levels, compact type and scalar Fourier character of the global tests
give the finite spectra on the compact quotients. In an upper sector with zero
ordinary action, use the same identity with an empty ordinary sum. Fourier and
compact-type reassembly give the comparison with the spherical pair at the
prescribed place. See Labesse (1990), Proposition 9, pp. 527–528, and §6,
pp. 528–529.

The local extraction uses weak approximation of a regular elliptic twisted lift
at the prescribed place, keeping its norm regular elliptic at the inert
stabilizing place. Rational norm descent gives a stable parameter. Matched
outside tests give a common nonzero factor, and shrinking the support at the
completely split cutoff isolates that rational parameter in the finite geometric
sums. The resulting local equality has a scalar from the conversion of the
prescribed place's ambient Haar measures to volume one. Use the same
centralizer Haar measure under the ordinary and twisted transports. A regular
elliptic norm with lift and norm in the hyperspecial levels gives a nonzero test
of the regular unit identity and fixes the volume-one scalar to one. Regular
continuity extends the equality to every regular elliptic norm.
See Clozel (1990), Lemma 6.7, pp. 291–292, and p. 295, and Haines,
*The base change fundamental lemma for central elements in parahoric Hecke
algebras*, arXiv:0808.3426v3, §§8.1–8.4, pp. 44–48.

`SimilitudeRegularFibreNormalization` states the extension from one choice of
regular representatives and compatible measures to the choices quantified in
`RegularStableMatching`. The regular centralizer transports agree under
changes of geometric conjugator because the regular centralizer is
commutative. Rational conjugation reindexes the terms with their transported
quotient measures. Multiplying the reference centralizer Haar measure by
\(q>0\) divides both sums by \(q\). Thus the equality from one extraction
applies to any common reference Haar measure. The class description supplies
finite representative families. On a regular elliptic class off norms,
`UnramifiedSimilitudeEllipticNormCriterion` identifies the cocentre condition
and `UnramifiedSimilitudeRegularNonNormVanishing` gives zero for the ordinary
sum. The twisted sum is empty. See Labesse, *Cohomologie, stabilisation et
changement de base*, Astérisque **257** (1999), Proposition 2.5.3, pp. 61–62,
and Lemme 3.7.1 and Proposition 3.7.2, pp. 90–91.

For a nonelliptic regular class, `SimilitudeRegularLeviFibreReduction` states
the selection of a proper standard Levi in which a conjugate of the parameter
is elliptic. The ordinary Levi fibre uses conjugacy by a block-diagonal frame
with the multiplier held fixed. The upper Levi fibre uses `IsLeviNormOf`.
The comparison asserts that inclusions induce bijections on rational classes
in both fibres. The ordinary and twisted constant-term statements and
`UnramifiedSimilitudeNormPairConstantTerm` give `SimilitudeRegularLeviSumDescent`.
It specifies a Levi norm pair, representative bijections and the transported
centralizer measures. With these measures both ambient sums are the
corresponding Levi sums times the same inverse square root of the relative
discriminant evaluated at the lower norm. The smaller similitude factor of
the Levi uses the lower-rank comparison, the general linear factors use their
spherical identity, and a remaining multiplier torus uses the torus norm
identity. `SimilitudeRegularSphericalDescent` states the resulting implication
from the regular class, norm, vanishing and normalized constant-term inputs
and the elliptic identities in all ranks. See Clozel (1990), Lemma 2.12,
pp. 267–268, and §6.3, pp. 291–292, and Haines (2009), §§3.3 and 4.1–4.4,
pp. 16–17 and 20–24.
