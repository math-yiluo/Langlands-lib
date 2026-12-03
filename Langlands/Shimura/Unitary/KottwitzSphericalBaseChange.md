# Spherical base change for the chart

The base-change convention is the Satake restriction map in Kottwitz,
*Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
§2.2, pp. 294–295. `SphericalBaseChange` specifies this map between the
spherical Hecke algebras for `TestDatum`. The algebras use rational
coefficients and give each hyperspecial subgroup volume one. The datum
requires the CM field to be unramified at \(p\). This puts both levels in the
unramified hyperspecial setting of Kottwitz (1984), §1.3, p. 288, and allows
unramified nonsplit quadratic factors in the chart.

## Normalized Satake transform

The lattice `Cocharacter E n` has one exponent for the multiplier and `n`
exponents for each real embedding of the totally real field. `cocharExtend`
uses the similitude equation and reversal of the diagonal entries to supply
the exponents at the conjugate CM embeddings. The chart's upper unipotent
radical is given by multiplier one and upper unitriangular matrices at all
CM embeddings.

`IwasawaExponents` supplies the cocharacter for every point of the coset space
`G(S)/J`, where `S` is the base or the unramified extension and `J` its
hyperspecial subgroup. Its specification identifies the fibre of exponent `a`
with the cosets of the products `a(p)u` for upper unipotent `u`. This is the
Iwasawa decomposition with valuations in the diagonal torus. Two such
products at `a` give the same coset exactly when their unipotent factors belong
to the same coset modulo the intersection with `J`. The unipotent Haar measure
of that intersection is one. Therefore the unipotent constant term can be
computed by summing the finitely many nonzero values on this fibre.

`satakeTransform` multiplies each contribution at exponent `a` by
`(√p)^(-r⟨2ρ,a⟩)`, the square root of the upper Borel modulus on `a(p)` when the
residue field has size `p^r`. The result is a finitely supported function on
the geometric cocharacter lattice. The sign of this power agrees with
`IsNormalizedLift`, since the unnormalized inducing character at `a(p)` is
the normalized one multiplied by the same square root of the modulus.

## Pushforward by the norm

`KottwitzDual.normCochar` applied to `frobeniusCMPerm hΦ θ` sums the first `r`
Frobenius pullbacks, where `r = localDegree p θ nfun * j`.
On the extension field's rational cocharacters,
which are fixed by the `r`th power, the sum is also the sum of arithmetic
Frobenius pullbacks. This is the lattice map dual to restriction of an
unramified parameter, evaluated on the `r`th power of geometric Frobenius.
The defining identity in `SphericalBaseChange` applies to every test function.
It pushes the normalized transform on the extension forward along this norm
and identifies it with the normalized transform of the image over the base.
The pairing with `2ρ` is invariant under the pinned action, so the modulus
factors for `a` and for its norm agree on the two fields. This accounts for
the rational coefficient convention even though the transform uses `√p`.

`SphericalBaseChange.fj` applies the homomorphism to `TestDatum.phi`, giving
the test function `f_j` of Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), §5, pp. 662–663.
`complexHeckeFunction` evaluates a rational Hecke element on the actual
group, using its values on the hyperspecial coset space.
