# Fourier inversion over the split centre on an orbit of a literal semistandard Levi

In the case `M = G` of the proof of Proposition VII.2.1 of Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
DOI 10.1017/S1474748003000082 (printed pp. 317–318), Fourier inversion on
`A_G` is applied on a discrete-series orbit `O`:
`∫_{A_G} χ_{ω'}(a⁻¹) ∫_O (E^G_G ψ_ω)(g) χ_ω(a) dω da` equals
`∑_{ω ∈ O ; χ_ω = χ_{ω'}} (E^G_G ψ_ω)(g)` when `χ_ω` and `χ_{ω'}` agree on the
compact part of `A_G`. Registered source: `waldspurger-2003-plancherel`,
SHA256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The module `RationalOrbitFourierInversion` proves this formula for a group
scheme `G` with its rational points. This module proves it on the literal
Levi subgroup `M = levi p` of a semistandard spectral index `p`, which is a
subgroup of the rational points of the ambient group and not the points of a
scheme. The groups, orbits and measures on `M` are those of
`RationalSemistandardCharacterMeasure`. They are transported from the model
scheme `L = m.scheme` of a `LeviModel` `m` through its point homeomorphism
`eM = m.pointHomeomorph : L(F) ≃ₜ* M`. The literal formula follows from the
scheme formula by this transport.

## Setting

Throughout, `m : LeviModel p` and `s : T → L` is a split component
(`hs : IsSplitComponent s`) of an affine commutative group scheme `T`, with
`hindex : (RenardCartan.splitValuationImage s).FiniteIndex`.

- `A_M = m.splitCenter s` is the image of `s(T(F))` in `M` under `eM`.
- `M¹ = commonNormKernel m.normCharacters` is the common kernel of the norm
  characters of `M`.
- `mu` is a Haar measure on `M ⧸ A_M` and `omega` a discrete-series class of
  `M` modulo `A_M`.
- `O = discreteSeriesOrbit (m.splitCenter s) ... m.normCharacters omega` is
  the orbit of `omega` under the unitary unramified characters `Im X(M)`.
- `normalizedOrbitMeasure m s hs hindex mu omega` is the normalized orbit
  measure on `O`.

## Declarations

- `splitCenterHomeomorph m s` is the restriction of `eM` to the split
  centres, a topological group isomorphism `s(T(F)) ≃ₜ* A_M`. It is
  `MulEquiv.subgroupMap` of `eM`, since `A_M` is by definition the image of
  `s(T(F))`. `splitCenterHomeomorph_coe` and `splitCenterHomeomorph_symm_coe`
  read it as `eM` and `eM⁻¹`, by `rfl`.
- `splitCenterHomeomorph_mem_commonNormKernel`: a point `a` of `s(T(F))` lies
  in `rationalCommonNormKernel L` if and only if its image lies in `M¹`. The
  norm characters of `M` are those of `L` composed with `eM⁻¹`.
- `orbitInversionIntegrand m s hs hindex mu omega cc η Φ` is the integrand
  `a ↦ η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω` on `A_M`. Here `cc : O → (A_M →* Circle)`
  stands for the restrictions to `A_M` of the central characters, `η` is a
  unitary character of `A_M` and `Φ : O → ℂ`. The integral is taken for
  `normalizedOrbitMeasure`.
- `orbitInversionIntegrand_splitCenterHomeomorph`: at the image `eC a` of a
  point `a` of `s(T(F))`, where `eC = splitCenterHomeomorph m s`, this
  integrand equals the scheme integrand `rationalOrbitInversionIntegrand` on
  the orbit of `intrinsicDiscreteSeriesClass m s hs mu omega`. That scheme
  integrand is evaluated at `a`, for the transported data
  `ω ↦ cc(orbitHomeomorph ω) ∘ eC`, `η ∘ eC` and `Φ ∘ orbitHomeomorph`. The
  proof unfolds `normalizedOrbitMeasure`, the image of the scheme orbit
  measure under `orbitHomeomorph`, and applies `integral_map_equiv`.
- `orbitInversion_twist_transport`: the twist law
  `cc(χ ω₀)(a) = χ(a) c(a)` on `M` implies the scheme twist law for the
  transported family and `c ∘ eC`. The proof uses `orbitHomeomorph_orbitMap`
  and the fact that `unitaryCharacterHomeomorph m` sends a character `z` of
  `L(F)` to `z ∘ eM⁻¹`.
- `integral_orbitInversionIntegrand` is the inversion formula. Its hypotheses:
  - `ν` is a left invariant measure on `A_M` for a Borel measurable structure;
  - `cc` satisfies the twist law with a character `c`;
  - `η = c` on `A_M ∩ M¹`;
  - `Φ` is continuous;
  - the integrand is integrable for `ν`.

  Its conclusion is

  `∫_{A_M} η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω dν(a) = (ν(A_M ∩ M¹).toReal : ℂ) · ∑_{ω ∈ O ; cc ω = η} Φ(ω)`.

  The scalar is the real number `ν(A_M ∩ M¹).toReal`, coerced to `ℂ`. The
  measure `ν` is not assumed to give `A_M ∩ M¹` finite mass, and integrability
  does not imply it (the zero integrand is integrable for every `ν`). If the
  mass is infinite, `toReal` gives `0`. For the Haar measure of `A_M`
  normalized as in the source, `A_M ∩ M¹` has mass one
  (`splitCenterSourceHaar_normKernel`, module
  `RationalSemistandardSplitCenterSourceHaar`, under the inclusion
  `A_M ∩ M¹ ⊂ K`).

  The proof equips `s(T(F))` with its Borel structure and the image measure
  `ν_L` of `ν` under `eC⁻¹`, which is left invariant
  (`isMulLeftInvariant_map`). The integral over `A_M` is the integral of the
  scheme integrand over `s(T(F))` for `ν_L`. The scheme theorem
  `integral_rationalOrbitInversionIntegrand`, for the connected reductive
  model `m.reductive`, computes it, with the scalar
  `(ν_L(s(T(F)) ∩ L¹).toReal : ℂ)`. The masses `ν_L(s(T(F)) ∩ L¹)` and
  `ν(A_M ∩ M¹)` are equal as values in `[0, ∞]`: `ν_L` is the image of `ν`, and
  `eC` carries `s(T(F)) ∩ L¹` onto `A_M ∩ M¹`
  (`splitCenterHomeomorph_mem_commonNormKernel`). Hence the real masses
  `toReal` agree, whether finite or not. The index
  sets correspond under `orbitHomeomorph`: `cc(ω) ∘ eC = η ∘ eC` if and only
  if `cc(ω) = η`, because `eC` is surjective (`MonoidHom.cancel_right`).
  Hence the finite sums agree (`finsum_mem_eq_of_bijOn`).
- `integral_orbitInversionIntegrand_eq_zero`: if `η ≠ c` at a point of
  `A_M ∩ M¹`, the twist law holds and `Φ` is continuous, the integral over `A_M`
  vanishes for every left invariant `ν`. The proof transports to the model as
  above and applies `integral_rationalOrbitInversionIntegrand_eq_zero`; the
  point of `A_M ∩ M¹` is carried to the model by `eC⁻¹` and
  `splitCenterHomeomorph_mem_commonNormKernel`.
- `integral_orbitInversionIntegrand_eq_finsum` is the inversion formula
  without the hypothesis `η = c` on `A_M ∩ M¹`, with the same scalar
  `(ν(A_M ∩ M¹).toReal : ℂ)` and the same hypotheses otherwise (any left
  invariant `ν`, possibly of infinite mass on `A_M ∩ M¹`). If `η = c` on
  `A_M ∩ M¹`, it is `integral_orbitInversionIntegrand`. If that hypothesis fails, both
  sides vanish: every `ω` is `χ ω₀` for a unitary unramified character `χ`
  (`isOpenQuotientMap_discreteSeriesOrbitMap`), `χ` is trivial on `M¹`, so
  `cc(ω) = η` would force `η = c` on `A_M ∩ M¹`; the index set is empty.
- `integrable_orbitInversionIntegrand` supplies the integrability hypothesis.
  The integrand is integrable for every left invariant `ν` on `A_M` with
  `ν(A_M ∩ M¹) < ∞` under the following assumptions:
  - `c` and `η` are continuous;
  - `cc` satisfies the twist law with `c`;
  - `Φ` is continuous;
  - `z ↦ Φ(χ_z ω₀)` is a smooth function on the finite torus
    (`IsSmoothFiniteTorusFunction`), where `χ_z = m.unitaryCoordinates.symm z`
    is the character of `M` with circle coordinates `z`.

  The proof transports to the model as above and applies
  `integrable_rationalOrbitInversionIntegrand` of
  `RationalSplitCenterSmoothIntegrability`. That theorem uses the canonical
  coordinates `rationalCanonicalUnitaryUnramifiedCharacterCoordinates` of the
  model. They agree with `m.unitaryCoordinates`, which is defined as the
  canonical coordinates composed with the inverse of
  `unitaryCharacterHomeomorph m`, so the smoothness hypotheses match by
  `orbitHomeomorph_orbitMap`.
- `finite_setOf_orbitCentral_eq`: under the twist law with a character `c`,
  the set `{ω ∈ O ; cc ω = η}` is finite for every character `η` of `A_M`
  (the proof uses `hindex`). It is contained in the image, under the scheme
  orbit map followed by `orbitHomeomorph`, of the set of unitary unramified
  characters `χ` of `L(F)` with `χ|_{s(T(F))} · (c ∘ eC) = η ∘ eC`. That set
  is finite by `finite_setOf_unitaryUnramifiedCharacter_mul_eq`. The inclusion
  holds because every class of `O` is `χ ω₀`
  (`isOpenQuotientMap_discreteSeriesOrbitMap`), and the transported twist law
  `orbitInversion_twist_transport` evaluates `cc(χ ω₀) ∘ eC`.
