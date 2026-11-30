# Test vectors for the constants of the regular-point weak expansion

This module states `WeakExpansionRegularTestVectorOnStatement`. It isolates one term of the
regular-point weak expansion by a single smooth dual vector of the induced representation. This
is the computation behind formulas (3) and (4) in the proof of Proposition V.1.1 in
J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), printed pp. 290–292. The module imports only
`RationalWeakExpansionRegularConstants` and uses the setting and notation of
`WeakExpansionRegularConstantsStatement` there.

In particular, write `L_s(v ⊗ ℓ)(m')` for

`lowerCompactCoefficient … (PM s) χ ((C s).value ((compactTensor χ).symm (v ⊗ ℓ))) m'`,

the coefficient `E^{M'}_{M' ∩ s·P}(c_{P'|P}(s, ω)(v ⊗ ℓ))` of the source evaluated at
`m' ∈ M'(F)`. Write `W(v ⊗ ℓ)(m')` for `weakCasselmanTensorValue … b m' (v ⊗ ℓ)`, the weak
constant term along `P'` of the coefficient of `v ⊗ ℓ` computed with a stable Casselman pairing
`b`. `Q : unitaryUnramifiedCharacters νM → Prop` is a predicate on the unitary unramified
characters of `M(F)`. Its premise `Q χ` follows `χ ∈ regularUnitaryTwists i ν I π.obj`, as in
the restricted statements of `RationalWeakExpansionRegularOnPredicate`.

## `WeakExpansionRegularTestVectorOnStatement`

Assume the premises of `WeakExpansionRegularConstantsStatement`: `π` square integrable modulo
`C_M` for `mu`, some simple root outside `I'`, `K` a special vertex compact, the Weyl
representatives lifted in `K`, and the common source normalization of the packages `PM s`.
Fix a regular unitary twist `χ` with `Q χ`, regular extensions `C s` of `c_{P'|P}(s, ·)` at
`χ`, an adapted compact-open normal basis, admissibility of the induced representation, a
stable Casselman pairing `b` and a Weyl index `s`. Suppose that `L_s(v ⊗ ℓ)(m') ≠ 0` for some
vector `v` of the induced representation, some smooth dual vector `ℓ` and some `m'`. Then there
is a smooth dual vector `ℓ` such that

- `W(v ⊗ ℓ)(m') = L_s(v ⊗ ℓ)(m')` for every vector `v` and every `m' ∈ M'(F)`, and
- `L_s(v ⊗ ℓ)(m') ≠ 0` for some `v` and `m'`.

## Relation to the source

By the coefficient identity on p. 290, `L_s(v ⊗ ℓ)(m') = γ(G|M')^{-1} ⟨π_s(m') v_s, ℓ_s⟩`: the
factor `γ(G|M')^{-1}` comes from the definition of `c_{P'|P}(s, ω)` and is included in `L_s`.
With formula (2), the weak coefficient is `Σ_s γ(P, s, ω) γ(G|M') L_s`, and the proof shows
`γ(P, s, ω) = γ(G|M')^{-1}`, that is, every coefficient of `L_s` in this sum equals `1`.

Formula (4) treats the index `s = 1` when `P ⊂ P'`. Identify the induced representation with
`Ind_{P'}^G π'`, where `π' = Ind_{M' ∩ P}^{M'} ω`. For a dual vector `v̌` supported in
`P'(Ū' ∩ K)` with `(J_{P̄'|P'}(π̌')v̌)(1) ≠ 0`, the computation on p. 292 gives, for every `v`,

`⟨j^w_{P'}(v), ǰ^w_{P̄'}(v̌)⟩_{P'} = γ(G|M')^{-1} ⟨v(1), (J_{P̄'|P'}(π̌')v̌)(1)⟩ = γ(G|M')^{-1} ⟨v_1, v̌_1⟩`.

Here `j^w_{P'}` and `ǰ^w_{P̄'}` are the weak Jacquet projections of `V` and of its smooth dual,
`v_1` and `v̌_1` are the components of index `1`, and the identity is at the Levi point `m' = 1`: the left side is the weak coefficient
`W(v ⊗ v̌)(1)` and the right side is the lower coefficient `L_1(v ⊗ v̌)(1)`. Replacing `v` by its
translate by `m' ∈ M'(F)` extends the equality to every Levi point. So `ℓ = v̌` has the property
of the statement at `s = 1`.

Formula (3), `γ(P, s, ω) = γ(P_1, st, t^{-1}ω)` for `t` in the Weyl group and
`P_1 ∈ 𝒫(t^{-1}·M)`, is proved by the transport `v = J_{P|t·P_1}(ω)λ(t)v_1`,
`v̌_1 = λ(t^{-1})J_{t·P_1|P}(ω̌)v̌` of the proof (pp. 290–291), where `v_1` and `v̌_1` now denote
vectors of `I_{P_1}^G t^{-1}ω` and of its smooth dual. By the adjunction formula IV.1 (11)
it preserves the weak coefficients, and it matches the paired components of index `s` with
those of index `st`. Take `t = s^{-1}` and `P_1 = P_s = (M' ∩ s·P)U' ⊂ P'`, so that the index
`s` becomes the index `1`. When the intertwining operators are invertible, the compact-cell
dual vector of formula (4) for `P_1` lifts to a dual vector `ℓ` of the induced representation,
and `ℓ` has the property of the statement at the index `s`.

The statement assumes that `L_s` does not vanish identically; it does not assert it. That
every `L_s` is a nonzero matrix coefficient follows from assertion (1) of the proof
(`WeakJacquetRegularDecompositionStatement`). Given a decomposition, the statement determines the
constants of the expansion: the module `RationalWeakExpansionRegularConstantsReduction` proves
`WeakExpansionRegularConstantsOnStatement` from `WeakJacquetRegularDecompositionOnStatement`
and this statement for the same `Q`.

This file states the test vector property and does not prove it.
