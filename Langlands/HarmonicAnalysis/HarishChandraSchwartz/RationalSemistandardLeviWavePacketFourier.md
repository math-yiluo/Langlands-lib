# The Fourier transform of a finite sum of orbit wave packets on a literal Levi

In the proof of Proposition VII.2.1 of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques (d'après Harish-Chandra)*, DOI
10.1017/S1474748003000082 (printed pp. 317–318), the constant term of a wave
packet along a parabolic with Levi `M` is, by VI.4.1(ii), a finite sum over
Weyl elements `w` of integrals over orbits `O_w` of Levi coefficients. Its
Fourier transform at a discrete series `ω'` of `M` is then computed as in the
case `M = G` (printed p. 318): Fourier inversion over the split centre `A_M`
reduces each orbit integral to a finite sum over the orbit points with the
central character of `ω'`, and the Schur orthogonality relations on `M`
modulo `A_M` pick out the term at `ω'`. This module proves that computation on
the literal Levi `M = levi p` of a semistandard spectral index `p`, for a
Levi model `m`, a split component `s` of its centre and the split centre
`A_M = m.splitCenter s`. Registered source: `waldspurger-2003-plancherel`,
SHA256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The orbits are the classes `OrbitClass m s hs mu` of discrete series of `M`
modulo `A_M` (for the Haar measure `mu` of `M ⧸ A_M`) under twisting by
unitary unramified characters, with chosen representatives
`orbitRepresentative`. On an orbit the measure is `normalizedOrbitMeasure`,
and the Levi coefficient of an orbit section at an orbit point is
`unitaryOrbitLeviCoefficient` of the module `ProductInducedOrbitLeviCoefficient`.

## Supporting facts

- `isClosed_splitCenter`: `A_M` is closed in `M`. It is the image of the
  closed image of the split component (`isClosed_range_splitComponent`) under
  the point homeomorphism of the Levi model.
- `orbitClassBase O` is the discrete-series class of the chosen representative
  of the orbit class `O`; `mk_orbitClassBase_orbit` states that every point of
  its orbit lies in `O`.
- `splitCentralCharacter_orbitMap`: on the orbit of a class `ω`, the
  restriction to `A_M` of the central character of the twist `ω ⊗ χ` is
  `a ↦ χ(a) χ_ω(a)`. This is `discreteSeriesCentralRestriction_orbitMap`, read
  in `ℂ`.
- `finsum_unitaryOrbitPairingTensor`: let `A` be a member of the orbit `O'`,
  `η` the restriction to `A_M` of its central character, and `Ψ` a family of
  coherent orbit sections. On the orbit of the base class of `O₀`, the finite
  sum of the pairing tensors `unitaryOrbitPairingTensor` into `A` of `Ψ_{O₀}`,
  over the orbit points with central restriction `η`, is the value
  `Ψ_{O'}(A)(x)` (`semistandardCoefficientEval`) if `O₀ = O'`, and `0`
  otherwise. If `O₀ = O'`, only the orbit point of `A` contributes
  (`unitaryOrbitPairingTensor_eq_zero` for the others) and its tensor is the
  section value (`unitaryOrbitPairingTensor_representative`). If `O₀ ≠ O'`, no
  point of the orbit of `O₀` has the class of `A`, so every term is `0`.
- `isSmoothFiniteTorusFunction_const_mul`: a constant multiple of a smooth
  function on a finite torus is smooth.
- `Langlands.CountableDual.inner_smul_right`: an inner product core over `ℂ` is
  linear in its second variable, `(x, r y) = r (x, y)`.

## The Fourier transform

`coefficientFourierTransform_leviOrbitSum`. Let `Ψ_O` be smooth coherent orbit
sections (`smoothOrbitSections m d`) for every orbit class `O`, `(O_w)_{w ∈ W}`
a family of orbit classes indexed by a finite set `W`, `x` a pair of points of
`G`, `γ ∈ ℂ`, and `f` an element of the Harish-Chandra space `Space Ξ σ` of
`M` with

`f(y) = γ ∑_{w ∈ W} ∫_{O_w} c_{Ψ_{O_w}}(ω)(x)(y) dω`,

where `c` is `unitaryOrbitLeviCoefficient` and `dω` is `normalizedOrbitMeasure`
on the orbit of the base class of `O_w`. Let `A` be a member of the orbit
`O'` with tempered coefficients for the weights `(Ξ, σ)`. Assume:

- `μ_A` is an s-finite measure on `A_M`, finite on compact sets and invariant
  under left and right translations, with `μ_A(A_M ∩ M¹) < ∞` for the common
  kernel `M¹` of the norm characters (`commonNormKernel`);
- `μ_G` is a measure on `M`, finite on compact sets and invariant under left
  and right translations and inversion; `(Ξ, σ)` are square-integrable weights
  for it (`L2Weights`), and `Ξ`, `σ` are invariant under inversion;
- the measure `ν_Q` on `A_M\M` is compatible with `μ_G` and `μ_A`
  (`IsCompatible`), and `normalLeftQuotientHomeomorph` carries it to `mu`,
  which is invariant under inversion.

Then the Fourier transform (`coefficientFourierTransform`) of `f` at `A`, with
the formal degree `semistandardOrbitFormalDegree` of `A`, is

`μ_A(A_M ∩ M¹) γ ∑_{w ∈ W, O_w = O'} Ψ_{O'}(A)(x)`,

written in Lean as `(μ_A(A_M ∩ M¹) γ) • ∑_{w ∈ W} (if O_w = O' then Ψ_{O'}(A)(x) else 0)`.

### Proof

Write `η` for the restriction to `A_M` of the central character of `A`, and
`e_w(ω)(y) = γ c_{Ψ_{O_w}}(ω)(x)(y)`. The theorem is an instance of
`coefficientFourierTransform_eq_smul_sum_finsum` (module
`FiniteWavePacketFourier`) on `M` with the closed central subgroup `A_M`, with
`S_w` the set of points of the orbit of `O_w` whose central restriction is
`η`, constant `c = μ_A(A_M ∩ M¹)` and tensors
`T_w(ω) = γ unitaryOrbitPairingTensor A Ψ_{O_w} ω x`. Its hypotheses are
checked as follows.

- `A_M` acts on `A` by `η` (`discreteSeriesUnitaryCentralCharacter_acts`),
  `η` is continuous, and `A` carries an invariant positive form `b`
  (`isUnitarizable_of_isSquareIntegrableModCentralSubgroup`). Its formal
  degree is positive (`representationFormalDegree_pos`) and equals
  `formalDegree` for the action by `η`
  (`representationFormalDegree_eq_formalDegree`).
- Central law: `e_w(ω)(a y) = χ_ω(a) e_w(ω)(y)` for `a ∈ A_M`, by
  `unitaryOrbitLeviCoefficient_central_mul`.
- Finiteness of `S_w`: `finite_setOf_orbitCentral_eq` (module
  `RationalSemistandardOrbitFourierInversion`), with the twist law
  `splitCentralCharacter_orbitMap`.
- Integrability over `A_M` of `a ↦ η(a⁻¹) ∫_{O_w} e_w(ω)(y) χ_ω(a) dω`:
  `integrable_orbitInversionIntegrand`, from the finiteness of
  `μ_A(A_M ∩ M¹)`, the continuity of `ω ↦ e_w(ω)(y)`
  (`continuous_unitaryOrbitLeviCoefficient`) and its smoothness in the torus
  coordinates of the orbit (`isSmoothFiniteTorusFunction_unitaryOrbitLeviCoefficient`).
- Fourier inversion: the integral of that function is
  `μ_A(A_M ∩ M¹) ∑_{ω ∈ S_w} e_w(ω)(y)` by
  `integral_orbitInversionIntegrand_eq_finsum`.
- Schur pairing: for `ω ∈ S_w` and every coefficient tensor `ψ'` of `A`,
  `q ↦ conj((E ψ')(q̇)) e_w(ω)(q̇)` is integrable on `A_M\M` with integral
  `d(A)⁻¹ (ψ', T_w(ω))`. This is `γ` times
  `unitaryOrbitLeviCoefficient_pairing` (module
  `ProductInducedOrbitLeviPairing`), with `formalDegree` replaced by the
  formal degree of `A` and `γ` moved into the second variable of the form by
  `Langlands.CountableDual.inner_smul_right`.

The read-off gives `c • ∑_{w ∈ W} ∑_{ω ∈ S_w} T_w(ω)`. By
`finsum_unitaryOrbitPairingTensor`, the inner sum is
`γ Ψ_{O'}(A)(x)` if `O_w = O'` and `0` otherwise, which is the stated value.

The proof elaborates with `maxHeartbeats` raised to `1600000`.

## Scope

The module computes the Fourier transform on `M` of a function given as a
finite sum of orbit integrals of Levi coefficients. It does not prove that the
constant term of a wave packet has this form (VI.4.1(ii)), nor the comparison
of the Fourier transform with the constant term (VII.1.2), nor the value of
`μ_A(A_M ∩ M¹)` for the normalized measures of the source.
