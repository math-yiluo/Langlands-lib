# Arthur's normalizing factors at the unramified places of split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCUnramifiedNormalizationStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`. The module defines the normalizing factor
`chamberNormalizingFactor` of the local chamber parabolics and states, as the closed proposition
`SplitBCUnramifiedNormalizationStatement`, that at a finite place the product of the two
Gindikin–Karpelevich constants equals the product of the two normalizing factors. The file states
this identity and does not prove it.

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61 (2013), §2.3. The normalizing factors
  `r_{P'|P}(λ, φ) = L(0, ρ^∨_{P'|P} ∘ φ_λ) ε(0, ρ^∨_{P'|P} ∘ φ_λ, ψ)⁻¹ ε(1/2, ρ^∨_{P'|P} ∘ φ_λ, ψ)
  L(1, ρ^∨_{P'|P} ∘ φ_λ)⁻¹` are (2.3.1)–(2.3.3), pp. 79–80. In the proof of Proposition 2.3.1,
  (2.3.15) on p. 85 is the identity `R_{P''|P}(π_{v,λ}) = R_{P''|P'}(π_{v,λ}) R_{P'|P}(π_{v,λ})`
  for the normalized local operators `R_{P'|P} = r_{P'|P}⁻¹ J_{P'|P}` at every place `v ≠ u`.
  Its case `P'' = P` is `R_{P|P'} R_{P'|P} = 1`. At a `p`-adic `v`, Arthur obtains (2.3.15)
  from the Whittaker models of `π_v` and Shahidi's results on the normalizing factors; at the
  places where `π_v` is unramified, the scalar form of its case `P'' = P` on the unramified
  vector can also be checked directly, as described below.
- W. Casselman, *The unramified principal series of p-adic groups I*, Compositio Math. 40
  (1980), Theorem 3.1 (formula of Gindikin–Karpelevich), which gives the scalar by which
  `J_{P'|P}(λ)` acts on the unramified vector. That scalar is `unramifiedConstant`
  (module `Langlands.Global.SplitBCUnramifiedConstant`).

On the unramified vector, `J_{P|P'}(λ) J_{P'|P}(λ)` therefore acts by `c_{P|P'} c_{P'|P}`, and
the case `P'' = P` of (2.3.15) on that vector is the scalar identity
`c_{P|P'} c_{P'|P} = r_{P|P'} r_{P'|P}` stated here.

## Definition

`chamberNormalizingFactor F C he he' wt pair cont`, for a `p`-adic field `F`, conventions
`C : ArthurNormalization.Conventions F (Correspondence.baseExtension F)` (reciprocity family,
local-constant system, additive character `C.ψ` with self-dual measure `C.μ`, geometric Frobenius
`C.Φ`), chamber weights `e`, `e'` of the cuts `c`, block characters `wt` and Weil–Deligne pairs
`pair` with continuity proofs `cont`, is

`ArthurNormalization.normalizingFactor (SplitBC.standardParabolic F) (localLevi b F c) C
  (ArthurNormalization.frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont) 0
  (localChamberParabolic F he) (localChamberParabolic F he')`,

that is Arthur's `r_{Q'|Q}(φ)` at `λ = 0` for the local chamber parabolics `Q`, `Q'` of the labels
`-e`, `-e'` (`localChamberParabolic`, the `K_v`-points of the global parabolics `P`, `P'` of `e`,
`e'` when `F = F_v`), as the product over the dual weights `β` of `ρ^∨_{Q'|Q}` of the rank-one
factors `L(0, A_β) ε(1/2, A_β, ψ) ε(0, A_β, ψ)⁻¹ L(1, A_β)⁻¹` of the pairs `A_β = pair β`
(`ArthurNormalization.rankOneFactor`). The block characters `wt` enter only through the exponents
`blockExponent wt β λ = ∑_i λ_i β(wt_i)`, which vanish at `λ = 0`; the twist `λ` is carried by
the Satake parameter `t` instead (as in `SplitBCUnramifiedGindikinKarpelevichStatement`).

## Statement

`SplitBCUnramifiedNormalizationStatement`: for every number field `K`, family `b`, `n`, cuts `c`,
chamber weights `e`, `e'` of `c` (`he`, `he'`), finite place `v` of `K` with
`F_v = CompletionPadic.padicField v`, nontrivial unitary additive character `ψ` of `F_v` with
self-dual Haar measure `μF`, and conventions `C` over `F_v` whose additive character `C.ψ`
corresponds to `ψ` (`Correspondence.IsBaseCharacter F_v ψ C.ψ`): for all block characters `wt`
and all `t ∈ (ℂˣ)^n` with

- `corootValue b n t q ≠ 1` for the roots `q` in `localMovingRoots F_v he he'` (the roots of
  `N_{Q'} ∩ N̄_Q`) and for those in `localMovingRoots F_v he' he` (the roots of
  `N_Q ∩ N̄_{Q'}`),

and all Weil–Deligne pairs `pair` (with continuity proofs `cont`) that are the block pairs
`ArthurNormalization.BlockPairs (BC.level b c) (SplitBC.unramifiedLeviParameter F_v b c t) pair`
of the unramified parameter of `M` with Satake parameter `t`
(module `Langlands.Endoscopy.GenericIntertwining.SplitBCUnramifiedParameter`),

`unramifiedConstant v μF he he' t * unramifiedConstant v μF he' he t =
  chamberNormalizingFactor F_v C he he' wt pair cont * chamberNormalizingFactor F_v C he' he wt pair cont`.

The hypothesis on `t` makes the denominators `1 - z_β` of the two constants nonzero. The
statement is made at the completions `F_v` of a number field, not over an arbitrary `p`-adic
field, because the volume factor of `unramifiedConstant` is that of the integral points of the
global group scheme (`localIntegralVolume`, built from `integralSubgroup K b n v`).

## The computation behind the identity

This is the mathematical argument, which the file does not formalize. Write `q = q_v`, `ϖ` for a
uniformizer, `z_α = χ_t(α^∨(ϖ))` (`corootValue`), and let `ψ` be trivial on `𝔭^a` and not on
`𝔭^{a-1}`.

- By definition, `unramifiedConstant v μF he he' t = vol_{he,he'} · ∏_β (1 - q⁻¹ z_{-β}) /
  (1 - z_{-β})` over the roots `β` of `N_{Q'} ∩ N̄_Q`. The roots of `N_Q ∩ N̄_{Q'}` are their
  negatives, so the product of the two constants is
  `vol_{he,he'} vol_{he',he} ∏_β (1 - q⁻¹ z_β)(1 - q⁻¹ z_β⁻¹) / ((1 - z_β)(1 - z_β⁻¹))`.
- The volume `localIntegralVolume` is taken for `splitBCArthurMeasure`, the product of copies
  of `μF` in the root coordinates of a Chevalley basis. In these coordinates the integral points
  of the quotient are those with all coordinates in `𝒪`, so each volume is `μF(𝒪)^m`, with `m`
  the number of moving roots. The self-dual measure of `ψ` has `μF(𝒪) = q^{a/2}`, so the product
  of the two volumes is `q^{am}`.
- The pairs of the weights of `ρ^∨_{Q'|Q} ⊕ ρ^∨_{Q|Q'}` are sums of unramified characters
  `unr(z)`, one for each root `α` of `N_{Q'} ∩ N̄_Q` and of `N_Q ∩ N̄_{Q'}`, with `z = z_α`. With
  `L(s, unr z) = (1 - z q^{-s})⁻¹`, the `L`-quotients give `(1 - q⁻¹ z_α) / (1 - z_α)` for each
  such `α`. Since `ε(s, unr z, ψ) = z^{-a} q^{-a(1/2 - s)}`, the quotient
  `ε(1/2, unr z, ψ) ε(0, unr z, ψ)⁻¹` is `q^{a/2}`, and the `2m` `ε`-quotients give `q^{am}`.

The two sides are invariant under `t ↦ t⁻¹` and under the exchange of `e` and `e'`.
