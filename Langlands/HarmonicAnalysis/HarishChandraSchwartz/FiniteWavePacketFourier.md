# The pairing and Fourier transform of a finite sum of wave packets

In the proof of Proposition VII.2.1 of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques (d'après Harish-Chandra)*, DOI
10.1017/S1474748003000082 (printed pp. 317–318), the constant term of a wave
packet along a parabolic with Levi `M'` is, by Proposition VI.4.1 (ii), a
finite sum over Weyl elements `s` of integrals over orbits. Each summand is a
wave packet on `M'`. The Fourier transform of this sum at a discrete series
`ω'` of `M'` is then computed as in the case `M = G` (printed p. 318): Fourier
inversion over `A_{M'}`, followed by the Hermitian analogues of the Schur
orthogonality relations III.1 (2) and (3). Registered source:
`waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The module `RationalOrbitWavePacketPairing` carries out the case `M = G` for a
single orbit of a group scheme. Its pairing theorem
`integral_conj_mul_integral_eq_finsum` assumes that the packet itself is
integrable against `conj K`. This module proves generic versions for a finite
sum of packets. Only the sum is assumed integrable, and the packets may live
on different measure spaces `O_w`. These theorems are stated for an abstract
locally compact group `G` with a closed central subgroup `A`, so they apply
to literal Levi subgroups as well as to points of group schemes.

## Pairing with a finite sum of packets

`integral_conj_mul_sum_integral_eq_sum_finsum`. Let `W` be a finite set and,
for `w ∈ W`, let `O_w` be a measure space with measure `ρ_w` and
`e_w(ω) : G → ℂ`, `ω ∈ O_w`, functions with
`e_w(ω)(a g) = cc_w(ω)(a) e_w(ω)(g)` for `a ∈ A`, where
`cc_w(ω) : A →* Circle`. Let `K : G → ℂ` satisfy `K(a g) = η(a) K(g)` for a
measurable unitary character `η`. The measures `μ_G`, `μ_A` and `ν` on `G`,
`A` and `A\G` are compatible (`IsCompatible`). Assume:

- `g ↦ conj(K(g)) ∑_{w ∈ W} ∫_{O_w} e_w(ω)(g) dρ_w(ω)` is integrable on `G`;
- for every `w ∈ W` and `g ∈ G`, the function
  `a ↦ η(a⁻¹) ∫_{O_w} e_w(ω)(g) cc_w(ω)(a) dρ_w(ω)` is integrable on `A`, with
  integral `c ∑_{ω ∈ S_w} e_w(ω)(g)`, for a constant `c` and finite sets
  `S_w ⊆ O_w`;
- for `w ∈ W` and `ω ∈ S_w`, the function `q ↦ conj(K(q̇)) e_w(ω)(q̇)` is
  integrable on `A\G`, where `q̇ = q.out` is the chosen representative.

Then

`∫_G conj(K(g)) ∑_{w ∈ W} ∫_{O_w} e_w(ω)(g) dρ_w(ω) dg =
c ∑_{w ∈ W} ∑_{ω ∈ S_w} ∫_{A\G} conj(K(q̇)) e_w(ω)(q̇) dν(q)`.

The proof applies `integral_centralProjection_mul_conj` to the unitary
character `η`, so the left side becomes the integral over `A\G` of `conj K`
times the central projection of the sum. The projection is computed termwise:
the twist law moves `a` into `cc_w(ω)(a)`, `integral_finsetSum` splits the
integral over `A` by the integrability hypothesis, and the inversion
hypothesis evaluates each term. The finite sums over `S_w` are rewritten as
sums over `Finset`s, and the integral over `A\G` is split by
`integral_finsetSum`.

## Reading off the Fourier transform

`coefficientFourierTransform_eq_smul_sum_finsum`. Let `P` be an admissible
smooth representation of `G` with tempered coefficients for weights `Ξ`, `σ`
(`hw : L2Weights μ_G Ξ σ`), on which `A ≤ Z(G)` acts by `η`. Let `b` be a
positive invariant form on `P` and `d ≠ 0` a real number. Let `f ∈ C(G)`
(`Space Ξ σ`) be equal to `∑_{w ∈ W} ∫_{O_w} e_w(ω) dρ_w(ω)`, with the
hypotheses on `e_w`, `cc_w`, `c` and `S_w` of the pairing theorem. Assume that
for `w ∈ W`, `ω ∈ S_w` and every coefficient tensor `ψ' ∈ P ⊗ P̃`, the function
`q ↦ conj((E ψ')(q̇)) e_w(ω)(q̇)` is integrable on `A\G` with integral
`d⁻¹ (ψ', T_w(ω))`. Here `T_w(ω) ∈ P ⊗ P̃` and `( , )` is the form
`coefficientTensorInvariantForm` induced by `b`. Then the Fourier transform of
`f` at `P` with factor `d` (`coefficientFourierTransform`) is

`c ∑_{w ∈ W} ∑_{ω ∈ S_w} T_w(ω)`.

The proof applies `coefficientFourierTransform_eq_smul_of_forall_integral` of
`RationalOrbitWavePacketFourier` with the scalar `c d⁻¹`. The pairing
`∫_G conj(E ψ') f` is computed by the pairing theorem with `K = E ψ'`. Its
total integrability is `integrable_conj_coefficientTensorMap_mul`, and its
central law is `coefficientTensorMap_mul_of_central`, using that `A` is
central. The form is additive in its second variable
(`InvariantPositiveForm.add_right`), so it commutes with the finite sums.

## Pairings of coefficients on `A\G`

Let `A` be a normal subgroup contained in the centre, `μ` a Haar measure on
`G/A` invariant under inversion and `ν` the measure on `A\G` corresponding to
`μ` under `normalLeftQuotientHomeomorph`. Let `P` and `B` be smooth
representations of `G` on which `A` acts by the same unitary character `η`,
with `P` irreducible and both square integrable modulo `A`. Let `ψ'` be a
coefficient tensor of `P` and `τ` one of `B`. These are the cases of the
hypothesis on `T_w(ω)` above. Unlike `integrable_conj_mul_out` and its
companions in `RationalOrbitWavePacketPairing`, they hold for arbitrary
representations, not only the chosen representatives of discrete-series
classes.

- `integrable_conj_coefficientTensorMap_mul_leftQuotient`: the function
  `q ↦ conj((E ψ')(q̇)) (E τ)(q̇)` is integrable on `A\G`. A positive invariant
  form on `P` exists by `isUnitarizable_of_isSquareIntegrable`, and
  `integrable_hermitianCoefficientIntegrand` gives integrability on `G/A`.
- `integral_conj_coefficientTensorMap_mul_leftQuotient_eq_zero`: if `B` is
  irreducible and not equivalent to `P`, the integral over `A\G` is `0`
  (`hermitianCoefficientPairing_eq_zero`).
- `integral_conj_coefficientTensorMap_mul_leftQuotient_of_equiv`: for an
  equivalence `ε : B ≃ P` and a positive invariant form `b` on `P`, the
  integral is `d(P)⁻¹ (ψ', ε_* τ)`, where `d(P)` is `formalDegree` for the
  action of `A` by `η` and `ε_* = coefficientTensorCongr ε`
  (`hermitianCoefficientPairing_eq_inner_of_equiv`).

In each case the integral over `A\G` is first rewritten as the Hermitian
pairing on `G/A` by `integral_leftQuotient_eq_hermitianCoefficientPairing`.
