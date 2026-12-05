# Kottwitz's Euler–Poincaré integrality on the Harris CM tower

This module states Kottwitz's Lemma 4.2, combined with Matsushima's formula and the integrality
of `a(π_f)`, on the Harris CM tower at a small level `U`. It does not prove the statement.

Notation, as in `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction`: `D`,
`C`, … , `U` is the datum of the Harris CM tower at the small level `U`, and
`K_U = (inverseOpposite U.obj).subgroup` is its ordinary level. For a rational place `ℓ` with
both families of derived-category instances (universes `wS` and `wR`) and a place `λ = lam` of
`K` above `ℓ`, `N^i_λ` is the space of vectors of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by `K_U`, and
for a representation `π_f` of `GG(A_f)` over `K`

`W^i(π_f)_λ = Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, N^i_λ)`

is the Hecke multiplicity space `cmHarrisLambdaTowerHeckeMultiplicity … lam i K_λ τλ U` of
`τλ = π_f ⊗_K K_λ`.

## `CMHarrisKottwitzEulerCharacteristicStatement`

Assume:

- every nonzero element of `A` is a unit;
- `3 ≤ n`, or there is a real place `τ` other than the distinguished one `C.distinguished`;
- `ρ` is irreducible over `K̄`;
- `π_f` is an admissible representation of `GG(A_f)` on a `K`-vector space `V`, irreducible
  after extension of scalars to `K̄`, with a nonzero vector fixed by `K_U`.

Then there is an integer `a` such that for every rational place `ℓ` with both families of
derived-category instances and every place `λ` of `K` above `ℓ`

`∑_{i = 0}^{2(n - 1)} (-1)^i dim_{K_λ} W^i(π_f)_λ = n · a`

in `ℤ`, with `Module.finrank` for the dimension. The integer `a` does not depend on `λ`.

## Origin

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §§1 and 3–4, printed pp. 655–661. Write `S_K` for the canonical
Shimura variety of level `K = K_U` of that paper (§1), of dimension `n - 1` for the Harris
signatures, `ξ` for the coefficient representation of `G(ℝ)` and `m(π)` for the multiplicity of
an automorphic representation `π` in the discrete spectrum. Let `Π_∞` be the set of irreducible
admissible representations of `G(ℝ)`, up to isomorphism, with the central and infinitesimal
characters of the contragredient of `ξ`, and `Π_∞⁰ ⊆ Π_∞` the discrete-series `L`-packet in it.

- Matsushima's formula for `S_K` (printed p. 655; Borel–Wallach VII.5.2) expresses the
  multiplicity spaces `W^i_{S_K}(π_f)` of `π_f` in `H^i(S_K(ℂ), ξ)` and gives
  `∑_i (-1)^i dim W^i_{S_K}(π_f) = ∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ)`, the sum running over the
  irreducible admissible representations `π_∞` of `G(ℝ)`, with
  `ep(π_∞ ⊗ ξ) = ∑_i (-1)^i dim H^i(𝔤, K_∞; π_∞ ⊗ ξ)`.
- Printed p. 657: let `f_∞` be `(-1)^{dim S_K}` times a pseudo-coefficient of one chosen member
  `π_∞⁰` of `Π_∞⁰`. Since the infinitesimal character is regular, `tr π_∞(f_∞)` is an integer for
  every `π_∞ ∈ Π_∞`, so `a(π_f) = ∑_{π_∞ ∈ Π_∞} m(π_f ⊗ π_∞) tr π_∞(f_∞)` is an integer.
- Lemma 3.2 (printed p. 659): let `f̄_∞` be the average over `Π_∞⁰` of the signed
  pseudo-coefficients of its members; it has the same stable orbital integrals as `f_∞`. For
  every irreducible `π_∞` with the central character of the contragredient of `ξ`,
  `tr π_∞(f̄_∞) = N_∞⁻¹ ep(π_∞ ⊗ ξ)` with `N_∞ = |Π_∞⁰| · |π_0(G(ℝ)/Z(ℝ))|`.
- Lemma 4.2 (printed p. 660, proved on p. 661): `a(π_f) = ∑_{π_∞} m(π_f ⊗ π_∞) N_∞⁻¹ ep(π_∞ ⊗ ξ)`.
  The proof applies the trace formula to `h f_∞` and `h f̄_∞`, for a Hecke function `h` isolating
  `π_f`; the two spectral sides agree because `f_∞` and `f̄_∞` have the same stable orbital
  integrals, and Lemma 3.2 evaluates the second.

So the alternating sum for `S_K` is `N_∞ · a(π_f)`. The complex points of the PEL moduli space
`X_U` of the Harris tower are the disjoint union of `|ker¹(ℚ, G)|` copies of `S_K(ℂ)`,
compatibly with the Hecke action and with the coefficient sheaves (R. Kottwitz, *Points on some
Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §8, printed p. 400;
M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, III.1,
printed p. 92). Hence the alternating sum for `X_U` is `|ker¹(ℚ, G)| · N_∞ · a(π_f)`.

For the Harris signatures, `(n - 1, 1)` at the distinguished real place and definite at the
others, the discrete-series packet has `|Π_∞⁰| = n` members (the index `n!/(n - 1)! = n` of the
real Weyl group in the complex Weyl group at the distinguished place, and `1` at the definite
places). When `3 ≤ n` or there is a second real place, the signature at some real place is not
balanced, so the common similitude factor of every element of `G(ℝ)` is positive; then `G(ℝ)/Z(ℝ)` is connected and `N_∞ = n`, and
`a = |ker¹(ℚ, G)| · a(π_f)`. The comparison of Betti and `λ`-adic cohomology, compatible with the
Hecke action and with extension of coefficients, identifies `W^i(π_f)_λ` with the multiplicity
space of `π_f` in the Betti cohomology extended to `K_λ`, so the integer `a` does not depend on
`λ`.

The statement is the form of these results used by Kottwitz's spectral isolation (5.4),
`RightFrame.CMHarrisKottwitzSpectralIsolationStatement` of
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction`. There, by
Matsushima's formula and the isolation clauses, the alternating trace of the isolating Hecke
function on the `N^i_λ` is the alternating sum of the dimensions of the `W^i(π_f)_λ`, and this
statement supplies the integer `a` of (5.5).
