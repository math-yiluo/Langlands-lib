# Factorization of spherical intertwining integrals

Let `B` be Borel data `(M, U, P)` with level `K` of a locally compact nonarchimedean group
`G`, satisfying the Iwasawa condition `hB : B.IsIwasawa` of `PrincipalSeriesSphericalVector`.
For an unramified character `χ` write `φ_χ = hB.iwasawaFunction (sphericalCharacter χ)` for
the spherical function, `φ_χ(p k) = δ_B^{1/2} χ(p)`.

## Absolute values of characters

* `absHom ν` is the character `m ↦ |ν(m)|` of `M`, with values in the positive reals inside
  `ℂˣ`; `UnramifiedCharacter.abs χ` is the unramified character `|χ|`.
* `UnramifiedCharacter.ext'`: unramified characters with the same underlying homomorphism are
  equal.
* `WeylRepresentative.translate_abs`: `|n χ| = n |χ|`.
* `sphericalCharacter_abs`: `δ_B^{1/2} |χ| = |δ_B^{1/2} χ|`, since `δ_B^{1/2}` is positive.
* `IsIwasawa.iwasawaFunction_absHom`: the function attached to `|ν|` is `|φ_ν|`, so that the
  spherical function of `|χ|` is `|φ_χ|`.

## Translation

`WeylRepresentative.translate_translate`: if the representatives satisfy `n = s n'` in `G`,
then `s (n' χ) = n χ`. The proof compares the Weyl classes, `[n] = [s] [n']`, and unfolds the
action `(w χ)(m) = χ(w⁻¹ m w)`.

## Continuity

`IsIwasawa.continuous_iwasawaFunction`: for `ν` trivial on `M ∩ K`, the function
`iwasawaFunction ν` is continuous, being constant on the open cosets `g K`.

## Spherical intertwining integrals

* `radicalHaar n` is the measure `levelHaarOn` on the intertwining radical
  `U_n = B.intertwiningRadical n = U ∩ n Ū n⁻¹`, normalized by `U_n ∩ K`. It is the measure
  `du` of `BorelData.SphericalCFunctionStatement`.
* `IsIwasawa.HasSphericalIntegral n χ c` states: for every `g ∈ G` the function
  `x ↦ φ_χ(n⁻¹ x g)` is integrable on `U_n` and its integral is `c · φ_{nχ}(g)`.

## Factorization

`IsIwasawa.hasSphericalIntegral_mul` (for second countable `G`): let `n, n', s` be Weyl
representatives with `n = s n'`, and let `e : U_{n'} × U_s ≃ₜ U_n` be a homeomorphism with
`e(a, c) = s a s⁻¹ c` such that `e(a, c) ∈ K` exactly when `a ∈ K` and `c ∈ K`. Assume `U_n`
and `U_s` are unimodular (`Aubert.General.IsUnimodularModulus`). If

* `HasSphericalIntegral n' χ c'` and `HasSphericalIntegral n' |χ| c''`,
* `HasSphericalIntegral s (n' χ) c_s` and `HasSphericalIntegral s (n' |χ|) c_s'`,

then `HasSphericalIntegral n χ (c' c_s)`.

Proof. By `map_prod_levelHaarOn` the measure of `U_n` is the pushforward of the product of the
measures of `U_{n'}` and `U_s` under `e`. Since `n⁻¹ e(a, c) g = n'⁻¹ a (s⁻¹ c g)`, the integral
along `n` becomes the double integral of `F(a, c) = φ_χ(n'⁻¹ a (s⁻¹ c g))`. `F` is continuous.
Its integrability on the product (`integrable_prod_iff'`) follows from the hypotheses for
`|χ|`: for each `c`, `a ↦ |F(a, c)|` is the integrand along `n'` for `|χ|` at `s⁻¹ c g`, with
integral `c'' φ_{n'|χ|}(s⁻¹ c g)`, and this is integrable in `c` by the hypothesis along `s`
for `n' |χ|`. Fubini (`integral_prod_symm`) then evaluates the inner integral along `n'` as
`c' φ_{n'χ}(s⁻¹ c g)` and the outer integral along `s` as `c' c_s φ_{s(n'χ)}(g)`, and
`s (n' χ) = n χ`.

This is the factorization of the intertwining operators `T_{w₁ w₂} = T_{w₁} T_{w₂}` for
`ℓ(w₁ w₂) = ℓ(w₁) + ℓ(w₂)` applied to spherical vectors, as in Casselman, *The unramified
principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3.
