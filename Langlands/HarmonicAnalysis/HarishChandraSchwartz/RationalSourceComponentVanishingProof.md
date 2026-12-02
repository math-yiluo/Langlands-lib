# Corollaire VII.2.3 at the source compact

This module proves Corollaire VII.2.3 of Waldspurger (2003) for the actual
semistandard wave packets, at the special compact `K` of the source: the theorem
`Langlands.HarishChandraSchwartz.rationalSourceComponentVanishing` proves the
proposition `RationalSourceComponentVanishingStatement` of
`RationalSourceWavePacketFourier`. Take the Schwartz packet `f_ψ` of a smooth
section `ψ` on one orbit of a semistandard Levi `M`. Its Fourier family vanishes
at every full index whose Levi `M'` is not conjugate to `M` by a rational point
of `G`. The proof derives this from Proposition VI.4.1(i), which the Library
proves as `nonconjugateConstantTermVanishing` in
`RationalSemistandardWavePacketConstantTermVanishingProof`.

The final theorem is in the namespace `Langlands.HarishChandraSchwartz`. All
other declarations are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

| Declaration | Content |
| --- | --- |
| `levisConjugate_symm` | `LevisConjugate` is symmetric |
| `orbitProductIntegrability_of_compact_eq` | `OrbitProductIntegrabilityStatement` at every full index `θ` with `(d θ.1).compact = K` (Lemme VI.2.2) |
| `fourierFamily_mem_componentSpace_of_compact_eq` | at such an index, the Fourier component of every Schwartz function is a smooth section (Proposition VII.1.3) |
| `fourierFamily_eq_zero_of_constantTermInd_eq_zero` | Lemme VII.1.2 at one full index: vanishing of the normalized constant term gives vanishing of the Fourier component |
| `sourceLeviQuotientHaar_of_eq` | the measures `sourceQuotientHaar` satisfy the normalization `SourceLeviQuotientHaar` of VI.4.1 |
| `componentVanishing_of_constantTermVanishing` | `ComponentVanishingStatement` from `NonconjugateConstantTermVanishingStatement` at the same data |
| `rationalSourceComponentVanishing` | `RationalSourceComponentVanishingStatement` (Corollaire VII.2.3 at the source compact), with no further hypotheses |

## Source

Waldspurger (2003), Proposition VII.2.2(i) and Corollaire VII.2.3, printed
pp. 318–319. Formula (1) of the proof of VII.2.2 writes the pairing of a packet
`f_ψ'` on an orbit `O'` of `M'` with a Schwartz function `f` as

```
(f_ψ', f)_G = ∫_{O'} μ(ω') (ψ'_ω', f̂(ω', P')) dω'.
```

The exchange of the two integrals is justified by Lemme VI.2.2 (printed p. 298),
and the inner integral is computed by Lemme VII.1.1(ii) (printed p. 314). When
the semisimple rank of `M'` is at most that of `M`, Lemme VII.1.2 (printed
p. 315) identifies `f̂_ψ(ω', P')` with the Fourier transform of the induced
constant term `f_ψ^{(P'),Ind}`. That constant term vanishes by Proposition
VI.4.1(i) (printed p. 306). The other case follows from the symmetry of the
pairing. Corollaire VII.2.3 then follows because the density `μ` is positive on
a dense set.

## The supporting results

`orbitProductIntegrability_of_compact_eq` is the integrability needed for
formula (1). It applies the criterion `integrable_prod_mul_of_le_weight` with
the test `f`, the density `conj ∘ GlobalForm.componentDensity` and the
coefficients `conj ∘ SourcePacket.coefficientMap`. The uniform bound of the
coefficients by `c Ξ` is
`RationalSemistandard.exists_norm_sourceCoefficient_le_rationalXi` (Lemme
VI.2.2). The integrability of `f Ξ` comes from `rationalL2Weights` and
`Space.integrable_mul`, since `Ξ` has tempered growth with exponent `0`. Both
results are in `RationalSourceProperPacketIntegrabilityProof`.

`fourierFamily_mem_componentSpace_of_compact_eq` and
`fourierFamily_eq_zero_of_constantTermInd_eq_zero` take the analytic inputs
`RationalSemistandardFourierAnalyticInputs` at the index from
`fourierAnalyticAt`. It requires the special compact properties of `K`, a
closed matrix embedding and `(d θ.1).compact = K`. In these inputs the Levi and
radical Haar measures are `subgroupCompactOpenHaar` of the traces of `K`, and
the ambient measure is `RationalDynamicSource.ambientHaar K hK`. The smoothness
is then `rationalSemistandardFourierFamilySmoothness`. The vanishing follows the
proof of `rationalSemistandardFourierFamily_apply_eq_zero_of_constantTermsVanish`
(`RationalSemistandardCuspidalFourierVanishing`) at one index: it applies the
generic `inducedFourierTransform_eq_zero_of_constantTermInd_eq_zero` (Lemme
VII.1.2) at every representative of the orbit. The hypothesis is the vanishing
of `constantTermInd` for the radical Haar measure
`subgroupCompactOpenHaar K hK (radical θ.1)` and the modulus
`semistandardUnipotentModulus θ.1`, at every pair of translates. This is
exactly the conclusion of `NonconjugateConstantTermVanishingStatement`.

The right invariance of `RationalDynamicSource.ambientHaar K hK`, which the
Fourier family needs, follows from the unimodularity of `G` through
`Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one` and
`ambient_modularCharacter`.

## The proof of `componentVanishing_of_constantTermVanishing`

Let `θ = (p, O)` and `θ' = (p', O')` be full indices whose Levis are not
conjugate, and let `v` be a smooth section at `θ`. The premise
`SourceCompactCompatibility` gives the special compact properties of `K` and
`(d q).compact = K` at every index `q`. The rank of an index is
`relativeRootRank` of the split torus of its chosen Levi model, as in
`NonconjugateConstantTermVanishingStatement`.

1. If `rank p' ≤ rank p`, `NonconjugateConstantTermVanishingStatement` gives
   the vanishing of the normalized constant term of the packet of `v` along
   `radical p'`, at every pair of translates. Then
   `fourierFamily_eq_zero_of_constantTermInd_eq_zero` gives vanishing of the
   Fourier component at `θ'`.
2. Otherwise `rank p ≤ rank p'`. By `component_eq_zero_iff_forall_pairing_eq_zero`
   at `θ'`, it suffices that the packet of every smooth section `v'` at `θ'` is
   orthogonal to the packet `f` of `v`. The theorem uses the density premises
   and `orbitProductIntegrability_of_compact_eq` at `θ'`. By
   `pairing_conj_symm` this pairing is the conjugate of the pairing of the
   packet of `v` with the packet `f'` of `v'`. By formula (1),
   `packet_pairing_eq_componentForm` at `θ`, the latter is
   `GlobalForm.componentForm θ v` evaluated at the Fourier component of `f'` at
   `θ`. That component vanishes by step 1 with the roles of `θ` and `θ'`
   exchanged, using `levisConjugate_symm`. So the pairing is zero.

The density premises are used only in step 2. The case split is on the ranks
directly, so the proof does not go through `NonconjugatePairingStatement`
(VII.2.2(i)).

## The proof of `rationalSourceComponentVanishing`

Fix the data and premises of `RationalSourceComponentVanishingStatement`. The
theorem applies `componentVanishing_of_constantTermVanishing` to them, with two
further inputs.

- The normalization `SourceLeviQuotientHaar` of the Levi quotient measures is
  `sourceLeviQuotientHaar_of_eq`, from the premise
  `mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK`.
- Proposition VI.4.1(i), `NonconjugateConstantTermVanishingStatement` at the same
  data, is `nonconjugateConstantTermVanishing`.

The premise `IsSpecialVertexCompact` is passed to
`NonconjugateConstantTermVanishingStatement`, which has it as a premise. The
premise `IsSourceCompactAt i K` and the standalone premises `(d p).compact = K`
and `(Q t).compact = K` are not used: the conclusion `ComponentVanishingStatement`
assumes `SourceCompactCompatibility` itself, which contains the special compact
properties of `K` and the latter two equalities.

[Waldspurger (2003), Proposition VII.2.2 and Corollaire VII.2.3, printed pp. 318–319](https://doi.org/10.1017/S1474748003000082)
