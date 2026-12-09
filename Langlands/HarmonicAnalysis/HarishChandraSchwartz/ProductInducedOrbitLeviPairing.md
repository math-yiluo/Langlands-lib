# Schur pairings of the Levi coefficients of an orbit section

In the proof of Proposition VII.2.1 of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques (d'après Harish-Chandra)*, DOI
10.1017/S1474748003000082 (printed pp. 317–318), the constant term of a wave
packet along a parabolic with Levi `M` is an integral over orbits of Levi
coefficients `m ↦ ⟨σ(m) v(g)⟩` of an induced coefficient section `v`. Its
Fourier transform at a discrete series `ω'` of `M` is read off as in the case
`M = G` (printed p. 318). This uses Fourier inversion over the split centre,
followed by Hermitian forms of the Schur orthogonality relations III.1 (2)
and (3) (printed p. 265) on `A_M\M`, the quotient of `M` by its split centre
`A_M`: the source states these relations on `A_G\G`, and the read-off applies
them with `M` in place of `G`. The statements below are made for the quotient
`M ⧸ C` by a central subgroup `C`. This module proves the three
facts about a single Levi coefficient that this read-off uses. Registered
source: `waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The statements are generic: `G` is a locally compact nonarchimedean group with
an actual semidirect decomposition `P = M U` (closed `U`). The inducing object
`π` is an irreducible admissible complex representation of `M`, square
integrable modulo a normal subgroup `C` of `M` contained in the centre, for a
Haar measure `μ` on `M ⧸ C`. The orbit is `discreteSeriesOrbit` of the class
of `π` under the unramified characters given by the norm characters `ν`. The
Levi coefficient at an orbit point `x` is `unitaryOrbitLeviCoefficient` of the
module `ProductInducedOrbitLeviCoefficient`. It is read at the representative
chosen by `unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective`, which
this module names `orbitPointRepresentative`.

## The central character of a Levi coefficient

`orbitPointRepresentative_spec` states that the chosen representative of an
orbit point `x` has class `x`.

`orbitPointRepresentative_central_acts`: `C` acts on the chosen representative
of `x` by the restriction to `C` of the central character of the class `x`
(`discreteSeriesCentralRestriction`). This is
`discreteSeriesUnitaryCentralCharacter_acts`, rewritten along the class
identity of the representative.

`unitaryOrbitLeviCoefficient_central_mul`: for `a ∈ C`, `m ∈ M` and
`g ∈ G × G`, the Levi coefficient satisfies

`c(x)(g)(a m) = χ_x(a) c(x)(g)(m)`,

where `χ_x` is that restriction. Since `a` is central, `a m = m a`, and the
law is `coefficientTensorMap_mul_of_central` for the action of `C` by `χ_x`.

## The pairing tensor

Fix an irreducible admissible representation `R` of `M`.
`unitaryOrbitPairingTensor R q x g` is the tensor in `R ⊗ R̃` obtained from the
value at `g` of the section `q` at the chosen representative `B_x` of `x`. If
`B_x` is equivalent to `R`, the value is carried to `R ⊗ R̃` along a chosen
equivalence by `coefficientTensorCongr`. Otherwise the tensor is `0`.

- `unitaryOrbitPairingTensor_eq_zero`: if `R` is square integrable modulo `C`
  and the class of `x` is not the class of `R`, the tensor is `0`. An
  equivalence `B_x ≃ R` would give an isomorphism of irreducible admissible
  representations and so equal classes.
- `unitaryOrbitPairingTensor_representative`: for a coherent section `q`
  (`coherentProductInducedOrbitSections`), a representative `A'` of the orbit,
  `R = A'` and the orbit point of `A'`, the tensor is the value `q(A')(g)`
  itself. The chosen representative and `A'` have the same class, so they are
  equivalent. Coherence identifies the two section values along the
  equivalence, and `productInducedCoefficientTransport_eval` evaluates the
  transport.

## The Schur pairing on `C\M`

`unitaryOrbitLeviCoefficient_pairing`. Assume that `μ` is invariant under
inversion, that every open subgroup of `M` contains a compact open subgroup,
and that the measure `ν_Q` on the left quotient `C\M` is carried to `μ` by
`normalLeftQuotientHomeomorph`. Let `R` be square integrable modulo `C`, with
`C` acting on `R` by a unitary character `η`, and let `b` be a positive
invariant form on `R`. Let `x` be an orbit point whose central character
restricts to `η` on `C`. Then for every coefficient tensor `ψ'` of `R`, the
function `y ↦ conj((E ψ')(ẏ)) c(x)(g)(ẏ)` on `C\M`, where `ẏ = y.out`, is
integrable for `ν_Q`, and

`∫_{C\M} conj((E ψ')(ẏ)) c(x)(g)(ẏ) dν_Q(y) = d(R)⁻¹ (ψ', T(x))`.

Here `d(R)` is `formalDegree` of `R` for the action of `C` by `η`, `( , )` is
the form `coefficientTensorInvariantForm` induced by `b`, and
`T(x) = unitaryOrbitPairingTensor R q x g`.

The chosen representative `B_x` is square integrable modulo `C`
(`unitaryOrbitRepresentative_isDiscreteSeries`), and by the central law above
`C` acts on it by `η`. The Levi coefficient is the coefficient
`E(q(B_x)(g))` of a tensor of `B_x`. Integrability is
`integrable_conj_coefficientTensorMap_mul_leftQuotient` of the module
`FiniteWavePacketFourier`. If `B_x` is equivalent to `R`, the integral is
`integral_conj_coefficientTensorMap_mul_leftQuotient_of_equiv` for the chosen
equivalence, which is how `T(x)` is defined. Otherwise both sides are `0`:
`integral_conj_coefficientTensorMap_mul_leftQuotient_eq_zero` gives the left
side, and the form is additive in its second variable, so `(ψ', 0) = 0`.

## Scope

The module proves the central law, the pairing tensor and its two evaluations,
and the Schur pairing of one Levi coefficient. It proves no integrability over
the split centre, Fourier inversion, constant-term formula or Fourier
transform of a wave packet.
