# Fourier coefficients of the invariant integral on a Cartan subgroup

`Langlands.RealReductive.CartanFourierCoefficientStatement` is S14.7 for a linear real
reductive group `R` with `R.IsConnectedRealPoints`. The group `⁰G = R.zeroGroup` carries
the Haar measure `μ`. The split character `χ` is continuous, and `A_G` acts by `χ⁻¹` on
the representations paired with Schwartz functions. [Real reductive groups design, WP14](../../../notes/representation/real-reductive-groups-design.md)

## The pairings

Part (a) asserts `μ`-integrability of `f Θ` for every `f ∈ 𝒞(⁰G)` and every regular
character `Θ` of an irreducible tempered representation with the specified split
character. The definitions are `schwartzSpace`, `IsTempered`, `HasSplitCharacter` and
`IsRegularCharacterFunction`. [Schwartz space](Schwartz.md) · [Regular characters](RegularCharacter.md)

In part (b), fix a θ-stable Cartan subgroup `H = T A_H` of `⁰G`, a positive system `Φ`,
and the ρ-cover `H̃ = R.rhoCover 𝔥 Φ`. The Haar measure on `H` and the measure on
`H\⁰G` are compatible with `μ`. The Haar measure `μCover` on `H̃` can be chosen freely.
The admissible pairs `(f,F)` consist of a Schwartz function `f` whose regular orbital
integrals vanish on all θ-stable Cartans of greater split rank, and a smooth `F` on `H̃`
agreeing with `R.invariantIntegral 𝔥 Φ νH f` at every regular point. S14.4 supplies this
extension. Part (b) asserts that `F` is integrable. [Invariant integral](InvariantIntegral.md) · [Smooth extension](InvariantIntegralExtensionStatement.md)

For each continuous unitary character `η` on `H̃`, the Fourier coefficient is
`∫_{H̃} F(x) η(x)⁻¹ dμCover(x)`. It vanishes for even `η`, since `F` is odd in the
cover coordinate. For genuine `η`, the coefficient is a finite linear combination
`Σ_i c_i ∫_{⁰G} f(g) Θ_i(g) dμ(g)` with all `c_i` and regular characters `Θ_i` chosen
uniformly in `(f,F)`. The summands and the vanishing case are specified below. The
constants absorb the normalization of `μCover`.

## The inducing parameters

The attached cuspidal pair `P = MAN` has `𝔞 = 𝔥 ∩ 𝔭` and `MA = Z_G(A)`. Put
`Φ_I = {α ∈ Φ | α is imaginary}`. The adapted positive system `Φ₀` has the same
imaginary positive roots, and its nonimaginary roots take positive real part at the
regular element of `𝔞` defining `P`. The subgroup `rhoCoverCompactPart 𝔥 Φ_I` is the
inverse image `T̃_I` of `T` in the imaginary-root cover `H̃_I = R.rhoCover 𝔥 Φ_I`.
Imaginary root characters are trivial on `A_H`, so `H̃_I` has a product description
`T̃_I × A_H`.

For lifts `x₀ = (h,z₀)` to the `Φ₀`-cover and `x_I = (h,z_I)` to `H̃_I`, set
`Σ = Φ₀ \ Φ_I` and `ζ = z₀ / (z_I |ξ_{2ρ_Σ}(h)|^{1/2})`. Transfer `x₀` to `x`
on the `Φ`-cover using `rhoCoverTransfer`. Then `IsImaginaryCoverTransfer` specifies
`η_I(x_I) = η(x) ζ⁻¹ κ(h)`, where `κ(h)` is the product of the signs of the real root
characters of `Φ \ Φ₀`. The relation holds for every pair of lifts of `h` and gives
a genuine unitary `η_I`. The phase follows by pairing the conjugate nonimaginary
complex roots in `Φ₀`, and the real-root signs follow from reversing the real
positive roots in the denominator. The complex root reversals contribute one
constant sign, which can be included in the coefficients `c_i`.

`HasNegativeImaginaryStabilizer` tests whether a normalizer representative of an
element of `W(⁰G,H)` fixes `η_I` under the imaginary-root cover transfers and has
imaginary signature `−1`. If such an element exists, the sum is empty. Otherwise
the characters `Θ_i` come from the irreducible tempered summands of
`P.normalizedInduction δ ν` with `P.IsBasicData δ ν`. The statement gives the
intertwining isometries whose pairwise orthogonal ranges span the induced space.
The split exponent `ν` agrees with the differential of `η_I⁻¹` on `𝔞 ∩ ⁰𝔤`. Its
central part gives the split action `χ⁻¹`.

`ParabolicPair.HasCompactCartanCoefficient` requires that the compact Cartan
numerator of a regular character of `δ` has a nonzero coefficient at
`η_I⁻¹|_{T̃_I}`. It uses `IsRhoCoverCoefficient` on a compact Cartan of `M`. The
chosen compact Cartan subalgebra of `M` is included in `𝔥` in the ambient algebra.
Its positive system consists of the restrictions of `Φ_I`, and the isomorphism
from its ρ-cover to `T̃_I` preserves the underlying element of `G` and the second
coordinate. The inverse character in both Levi parameters follows from the
Fourier convention `∫ F η⁻¹`. For example, on a compact circle with no roots,
`F(t,z) = zf(t)` pairs with `η(t,z) = zt` to give the character integral
`∫ f(t)t⁻¹ dt`. [Discrete series Cartan characters](DiscreteSeriesCartanCharacterStatement.md)

## Sources and derivation

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II*, Acta Math. **116**
(1966), Theorem 7, printed pp. 38–39, supplies the growth bound for the regular
character multiplied by the square root of the discriminant. For (a), the
Schwartz bounds for the invariant integral applied to positive compact
approximants give the required decay of the absolute orbital integrals. Weyl
integration then gives absolute integrability of `f Θ`. [Invariant integral regularity](InvariantIntegralRegularityStatement.md)

Shelstad, *Characters and Inner Forms of a Quasi-split Group over ℝ* (1979),
Lemma 5.3, printed pp. 40–41, gives the stable form of the Fourier coefficient
identity. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs* (1994),
§§3.2–3.3, printed pp. 579–582, gives the imaginary-root normalization and
signature and uses the ordinary analogue in Corollary 3.3.2 (c).

For the ordinary form in (b), the phase of the imaginary-root denominator gives
an invariant integral on `H̃_I` that transforms by the imaginary signature.
The transfer identifies its pairing with `η_I⁻¹` with the original pairing up to
a sign and the Haar normalization. A stabilizer element of negative signature
therefore forces the coefficient to vanish. In the other case, S14.5 supplies
the compact Levi numerator. Weyl integration applied to the induced regular
character uses only Cartans conjugate into `MA`, by S14.6. Among these, the higher
split ranks vanish by hypothesis and the Cartans of the same split rank are
conjugate to `H`. On `H`, S14.6 expresses the integrand in terms of the Levi
numerator. Its signed translates give the same coefficient after the Weyl
changes of variables, and additivity over the tempered summands gives the finite
combination. [Induced Cartan characters](InducedCartanCharacterStatement.md) · [Weyl integration](WeylIntegrationStatement.md)
