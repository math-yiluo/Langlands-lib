# Waldspurger VII.2.1 and VII.2.3 at the source compact

This module states two results of Waldspurger (2003) on the Fourier
transforms of the Library's actual semistandard wave packets. Each is closed
over all data and specialized to one normalization: a compact `K` that is the
fixer of a special vertex, the quotient Haar measures of the Levi subgroups
normalized by `K`, and compact pictures and density data that all use `K`.
The module states the two results and proves neither.

| Declaration | Source | Content |
| --- | --- | --- |
| `RationalSourceInvariantFourierWeylSumStatement` | Proposition VII.2.1, for the components of an invariant family | the Fourier family of the wave packet of the component `ψ[O, P]` at `(O', P)` is `γ(G\|M) c(G\|M)²` times the number of classes `s ∈ W(G\|M)` with `s O = O'`, times `ψ[O', P]` |
| `RationalSourceComponentVanishingStatement` | Corollaire VII.2.3 | the Fourier family of the wave packet of any `v ∈ C^∞(O, P)` vanishes at every full index whose Levi is not conjugate to `M` |

Both are in the namespace `Langlands.HarishChandraSchwartz`. They keep the
field universe `u` and the representation-carrier universe `uV` independent.

## The common data

Both statements quantify over a nonarchimedean local field `F` of any
characteristic, an affine connected reductive group scheme `G` locally of
finite type over `F`, a maximal split torus `i : S ⟶ G` and a generic
cocharacter `ν`, which fixes the minimal semistandard parabolic. The further
data are:

- an open subgroup `K` of `G(F)` that is compact and satisfies the Iwasawa
  decomposition with the minimal parabolic `standardParabolicPoints i ν ∅`.
  It satisfies `WeakExpansion.IsSpecialVertexCompact ν hi K`: it is the
  compact stabilizer of a special vertex of an apartment of the torus, with
  the published special compact properties (Waldspurger I.1). It also
  satisfies `IsSourceCompactAt i K.toSubgroup`: `K` is a maximal compact
  open subgroup and the compact stabilizer of a special vertex of an
  apartment of the torus whose data satisfy `IsOmegaCompatible` for a
  centralizer datum. This proposition is the first conjunct of
  `HasIntrinsicSourceNormalization`, the normalization condition that the
  Levi normalizations of a Weyl section comparison satisfy;
- a matrix representation `ρ` of `G` that is a closed immersion. It defines
  the height `rationalHeight ρ` of the Schwartz space;
- for every semistandard index `p`, a split component `a p` of the chosen
  closed Levi model with finite-index valuation image (`hindex`), and the
  measure `mu p` on the quotient of the literal Levi by its split center. The
  measure must equal `(chosenLeviModel p).sourceQuotientHaar (a p) K hK`, the
  Haar measure that gives the image of `K ∩ M` mass one;
- compact data `d p` for the compact pictures of the induced
  representations, with `(d p).compact = K`;
- the scalar data `Q t : OrbitPacketData …` of the actual Plancherel density
  at the chosen representative of the orbit of every full index
  `t = (P, O)`, with `(Q t).compact = K`;
- `hmem : ComponentSchwartzMembershipStatement …`, the membership of every
  one-orbit wave packet in the Schwartz space (Proposition VI.3.1). It lets
  `schwartzPacket … t v` regard the wave packet `f_v` of
  `v ∈ C^∞(O, P)` as an element of `RationalSchwartzSpace hK hPK ρ`;
- the inputs of the actual Fourier family `rationalSemistandardFourierFamily`:
  the `L²` weight condition `hsw` for the Haar measure of `G(F)` that gives
  `K` mass one, the modular normalizations `hdelta`, and tempered
  coefficients `hT` of the induced representations of square-integrable
  representations of the Levi subgroups. On the component of a full index
  `(O', P')` and an inducing representative `ω'` of `O'`, the Fourier family
  of `f` is the Fourier tensor `f̂(ω', P')` of VII.1.

The Fourier family takes values in the full product over the full indices
`(O', P')` and the inducing representatives of `O'`. Equalities between
components are equalities of functions on the inducing representatives.

## VII.2.1 for invariant families

Waldspurger's Proposition VII.2.1 (printed p. 317) states that for
`ψ ∈ C^∞(O, P)` and `ω' ∈ E_2(M)`,

\[
\widehat f_\psi(\omega',P)=\gamma(G\mid M)\,c(G\mid M)^2
\sum_{\substack{s\in W(G\mid M)\\ s^{-1}\omega'\in\mathcal O}}
{}^\circ c_{P\mid P}(s,s^{-1}\omega')\,\psi_{s^{-1}\omega'} .
\]

`RationalSourceInvariantFourierWeylSumStatement` states this identity for
sections that are the components of invariant families. Besides the common
data, it quantifies over a Weyl section comparison
`C : WeylSectionComparisonData a ha mu d hG`, which supplies the cocharacter
presentations `C.presentation` used by the packets, and the invariant
families `ψ` in `rationalSemistandardThetaInvariantSections C`. For every
full index `t = (P, O)` and every orbit `O'` of the Levi of `P`, with
`t' = ⟨t.1, O'⟩`, its conclusion is

```
Fourier (schwartzPacket … t (rationalSemistandardThetaComponent a ha mu d t ψ)) t'
  = (sourceWeylScale hG C.presentation hK t.1 : ℂ) •
      orbitWeylSum a ha mu t t' (C.centralizer_le t.1) (fun _ => ψ t')
```

where `ψ t'` is the component `ψ[O', P]` of the family. In words:

- `sourceWeylScale hG C.presentation hK t.1` is `γ(G|M) c(G|M)²`, the
  product of `SourceConstants.gammaReal` and the square of
  `SourceConstants.cReal` for the Levi of `t.1` and `K`;
- `orbitWeylSum` sums over `OrbitWeylTransporters a ha mu t t' …`, the
  classes `s` of the relative Weyl group that normalize the Levi `M` (taken
  modulo the Weyl group of `M`, the group `W(G|M)` of the source) and carry
  `O` to `O'`. Each class contributes once. With the constant summand, the
  sum is the number of these classes times `ψ[O', P]`; it is zero when no
  class carries `O` to `O'`.

The right side is the source's right side for `ψ[O, P]`. The condition
`s⁻¹ω' ∈ O` on the classes is `s O = O'` for the orbit `O'` of `ω'`. The
invariance condition of VI.3 (printed p. 306),
\(\psi[s\mathcal O,P']_{s\omega}={}^\circ c_{P'\mid P}(s,\omega)\,\psi[\mathcal O,P]_\omega\),
taken with `P' = P` and `ω = s⁻¹ω'`, says that every summand
\({}^\circ c_{P\mid P}(s,s^{-1}\omega')\,\psi[\mathcal O,P]_{s^{-1}\omega'}\)
equals \(\psi[\mathcal O',P]_{\omega'}\). In the Library this invariance is
`IsWeylInvariant C`: at every compact lift `n` of a Weyl class from `t.1` to
an index `q` and every inducing representative `A`, the value of the family
at `C.target t q n` and `C.representative t q n A` is the actual normalized
comparison `C.fiberComparison t q n A` applied to its value at `t` and `A`.

Every class `s` counted by `orbitWeylSum` has a compact lift `n` from `t.1`
to `t.1` (`WeylSectionComparisonData.exists_lift`). The target
`C.target t t.1 n` is then `t'`: both full indices are carried from `t` by
`s` and have the same parabolic
(`WeylSectionComparisonData.target_transports` and
`Association.WeylTransports.eq_of_same_parabolic`). The condition at such an
`n` is the Library form of the identity above with `P' = P`.

The general form of VII.2.1 in the Library,
`WavePacketPairing.FourierWeylSumStatement`, takes an arbitrary section `v`.
Its summands are normalized Weyl sections that depend on a Levi
normalization `D` matching the quotient measures and on the premise
`OrbitWeylDescentStatement`. The statement here does not involve such
sections. Its summands are the components of the invariant family itself.

## VII.2.3

Waldspurger's Corollaire VII.2.3 (printed p. 319): let `P = MU` and
`P' = M'U'` be semistandard parabolic subgroups, `O ⊂ E_2(M)` an orbit,
`ω' ∈ E_2(M')` and `ψ ∈ C^∞(O, P)`. If `M'` is not conjugate to `M`, then
\(\widehat f_\psi(\omega',P')=0\).

`RationalSourceComponentVanishingStatement` takes, besides the common data,
arbitrary cocharacter presentations `rs` of the Levi subgroups and density
data `Q` for them. It assumes that the actual density is nonnegative and
positive on a dense set (`GlobalForm.DensityNonnegative` and
`GlobalForm.DensityPositiveDense`). Its conclusion is
`WavePacketPairing.ComponentVanishingStatement … hmem`. That proposition
assumes `SourceCompactCompatibility`, which holds here: the special compact
properties of `K` are part of `IsSpecialVertexCompact`, and every compact
picture and every density datum uses `K`. Under that assumption, for every
full index `θ`, every `v ∈ C^∞(θ)` and every full index `θ'` whose Levi is
not conjugate to the Levi of `θ` (`¬ LevisConjugate θ.1 θ'.1`), the Fourier
family of `schwartzPacket … θ v` vanishes at `θ'`.

The source deduces the vanishing at every point of the orbit `O'` of `ω'`
from the vanishing of
\(\int_{\mathcal O'}\mu(\omega'')\,(\psi'_{\omega''},\widehat f_\psi(\omega'',P'))\,d\omega''\)
for every `ψ' ∈ C^∞(O', P')`. This uses the positivity of the function `μ`
of V.2. The Library defines the density from the data `Q`. The statement
assumes the two positivity properties, as `SynthesisInverse.SynthesisInverseStatement`
does.

## Use

The source proves the second assertion of Theorem VII.2.5 (printed p. 320)
from Propositions VII.2.1 and VII.2.2, Corollaire VII.2.3 and Lemma VII.1.4.
At the source compact, that assertion is `RationalSourceSynthesisInverseStatement`.
The synthesis of an invariant family is a weighted sum of the wave packets of
its components. VII.2.3 removes the components with nonconjugate Levi.
Lemma VII.1.4 is proved in the Library as
`rationalSemistandardFourierCovariance_of_fiberTransport` together with
`rationalSemistandardFourierFiberTransport`. It moves each remaining
component to the parabolic of the summand, where the statement on invariant
families applies. This module contains no such derivation.

Both statements apply at the data and premises of that assertion, that is,
of `RationalSourceSynthesisInverseStatement` together with
`SynthesisInverse.SynthesisInverseStatement`, with `rs = C.presentation` for
VII.2.3. Every premise of the two statements is one of these, except `hmem`.
`hmem` follows from the premise `SchwartzMembershipStatement` there by
`SynthesisIsometry.componentSchwartzMembership_of_schwartzMembership`: the
weighted synthesis of a family supported at one full index is the packet of
its component times a positive source weight. The premise
`SourceCompactCompatibility` inside `ComponentVanishingStatement` follows
from `IsSpecialVertexCompact`, `(d p).compact = K` and `(Q t).compact = K`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup and the
  normalization of the Haar measures of the closed subgroups.
- V.2, printed p. 292: the function `μ`.
- VI.3, printed p. 306: the invariant families `C^∞(Θ)^inv`.
- Proposition VII.2.1, printed pp. 317–318.
- Corollaire VII.2.3, printed p. 319.
- Theorem VII.2.5, printed p. 320.
