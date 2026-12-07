# The normalized constant term of the Kazhdan–Patterson Eisenstein series: reduction

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermReduction` proves that the
holomorphy of the normalized Borel constant term of the Kazhdan–Patterson Eisenstein series,
`Langlands.KazhdanPatterson.KPNormalizedConstantTermHolomorphyStatement`, follows from four
statements of the Library:

- `Langlands.Global.HeckeCompletedLFunctionPolesStatement` (module
  `Langlands.Global.Factors.HeckeCompletedLFunctionPolesStatement`) gives the local forms of a
  completed Hecke L-function. Its germ has a simple pole at `s₀` if `χ‖·‖^{s₀}` is trivial or
  the idele norm. Otherwise the germ has a holomorphic representative that agrees with the
  supplied function near `s₀` wherever it is analytic.
- `KPContinuedConstantTermStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement`): the constant term of the
  continued series is meromorphic with the domain `U` and equals the sum of the continued
  intertwining integrals;
- `KPNormalizedIntertwiningHolomorphyStatement` and `KPIntertwiningDivisorPairingStatement`
  (module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement`) give the
  normalization and the divisor pairing. At a fixed `g`, let `M_w(ν)` be the coefficient
  of the continued intertwining integral after removal of the Iwasawa height `‖t‖^{wν}`.
  For each `w` there is a neighbourhood `W_w` of the chamber point, independent of `g`, on
  which a holomorphic function `h_w` satisfies
  `(∏_{α ∈ N(w)} Λ_α(1 + z_α)) M_w = (∏_{α ∈ N(w)} Λ_α(z_α)) h_w` at points of `W_w ∩ DM`
  where the `Λ_α` are analytic at both arguments. Here `DM` is the common holomorphy domain of
  the continuations. On the divisor `ω_α^n = 1`
  in the strip `n⟨λ + Re ν, β⟩ > -1` for all positive `β`, suppose `M_w` and `M_{w s_α}`
  agree locally on their respective domains with analytic germs represented by `c₁` and `c₂`.
  The pairing is
  `‖t‖^{wν} c₁(ν) + ‖t‖^{w s_α ν} c₂(ν) = 0`.

The module does not prove these four statements.

## Results

All declarations are in the namespace `Langlands.KazhdanPatterson`.

- `rootCharacter_one_add_eq_norm_iff`: `χ‖·‖^{1 + z}` is the idele norm if and only if `χ‖·‖^z`
  is trivial, since `‖x‖^{1 + z} = ‖x‖ · ‖x‖^z`.
- `rootCharacter_one_add_ne_one`: if `|χ| = ‖·‖^k` and `k + 1 + Re z > 0`, then `χ‖·‖^{1 + z}` is
  not trivial: its absolute value is `‖·‖^{k + 1 + Re z}`, and some idele has norm different from
  `1` (`exists_full_ne_one`).
- `exists_completedLFunction_local`: the local form of a completed Hecke L-function at a point,
  from `HeckeCompletedLFunctionPolesStatement`, with exponent `1` at a pole and `0` elsewhere.
- `kpNormalizedConstantTermHolomorphyProperties_of_inputs`: for a cover given by
  restricted-product cocycle data `D`, `KPContinuedConstantTermProperties`,
  `KPNormalizedIntertwiningHolomorphyProperties` and `KPIntertwiningDivisorPairingProperties` with
  `HeckeCompletedLFunctionPolesStatement` imply `KPNormalizedConstantTermHolomorphyProperties`.
- `kpNormalizedConstantTermHolomorphyStatement_of_inputs`: the four statements imply
  `KPNormalizedConstantTermHolomorphyStatement`, by specializing the previous theorem to the cover
  of Kazhdan and Patterson.

## Proof of `kpNormalizedConstantTermHolomorphyProperties_of_inputs`

Fix `ω`, its real exponent `λ`, the root characters `χ_{ij}` with completed L-functions `Λ_{ij}`,
`Eis` and `U`, a section `f` and `ν₀` with `λ + Re ν₀` in the closed dominant chamber and off the
hyperplanes `T_α`. `KPContinuedConstantTermProperties` gives a covolume-one measure `μ`,
continuations `M_w` of the intertwining integrals with a common domain `DM`, the meromorphy of the
constant term on `U` and the expansion `CT = ∑_w ‖t‖^{wν} M_w` on `U ∩ DM`.

A positive root `p = (i, j)` is active if `χ_p ‖·‖^{z_p(ν₀)}` is trivial, `z_p(ν) = n(νᵢ - νⱼ)`.

- At `1 + z_p(ν₀)`: if `p` is active, `χ_p‖·‖^{1 + z_p(ν₀)}` is the idele norm
  (`rootCharacter_one_add_eq_norm_iff`). It is never trivial, because
  `|χ_p| = ‖·‖^{n(λᵢ - λⱼ)}` (`IsKPRootPowerHeckeCharacter.norm_onIdeles`) and
  `n(λᵢ - λⱼ) + 1 + n Re(ν₀ᵢ - ν₀ⱼ) ≥ 1` in the closed chamber (`rootCharacter_one_add_ne_one`).
  So `Λ_p(1 + z_p)` has a simple pole at `ν₀` exactly when `p` is active.
- At `z_p(ν₀)`: `χ_p‖·‖^{z_p(ν₀)}` is trivial exactly when `p` is active, and it is not the idele
  norm because `ν₀` lies off `T_p`. So `Λ_p(z_p)` has a simple pole at `ν₀` exactly when `p` is
  active.

`exists_completedLFunction_local` gives the functions `c1 p`, `c0 p` of
`NormalizedConstantTerm.exists_differentiableOn_normalizedWeylSum`.
`KPNormalizedIntertwiningHolomorphyProperties`, applied to each `M_w`, gives neighbourhoods `W_w`
and, for each `g`, the holomorphic functions `hw_w`. The neighbourhood `W` is a ball around `ν₀`
inside every `W_w`, on which the local forms of the L-functions hold and on which
`n⟨λ + Re ν, β⟩ > -1` for every positive root `β`; it does not depend on `g`. For each `g`, with
the heights `ht_w(ν) = ‖t‖^{wν}` for a fixed Iwasawa diagonal `t` of the image of `g` (entire by
`differentiable_borelHeightCharacter`), `KPIntertwiningDivisorPairingProperties` gives the pairing
hypothesis on `W`, and `exists_differentiableOn_normalizedWeylSum` gives the holomorphic function.
`IsMeromorphicOn` supplies the openness and density of `DM` and `U` and the continuity of `M_w` and
of the constant term (`isHolomorphicOn_iff_differentiableOn`).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
Theorem II.1.3 (printed p. 111) and its proof (printed pp. 111–113).
