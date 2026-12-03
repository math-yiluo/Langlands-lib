# The dual identity of the auxiliary test vectors in a fixed family

The module `RationalWeakExpansionAuxiliaryPositivePairing` proves two pairing identities for
the auxiliary dual vector `ǔ` at one unramified parameter `z`. The vector `ǔ` depends on `z`.
This module replaces it by a finite family `b₁, …, b_r` of sections of the contragredient that
does not depend on `z`. The result is a scalar identity whose terms are pairings of the two
factors `F₊(z)` and `F₋(z⁻¹)` of the c-family with fixed vectors. The module
`RationalWeakExpansionAuxiliaryContinuation` continues such identities in `z`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- The proof of V.1.1 (4), printed p. 292 (one-based PDF p. 58), computes the scalar of the
  Jacquet pairing in the nested case using a dual section supported in `P'(Ū' ∩ K)`.

The statement below is a derived lemma for the proof of V.1.1 (4). The source does not state
it. The source proves (4) through asymptotics in `a ∈ A_{M'}`; here the comparison is made at
parameters `z` where the integrals converge and is then continued in `z`, which uses the
rationality of the intertwining integrals (Théorème IV.1.1, printed p. 278, one-based PDF
p. 44).

## Setting

The setting of `RationalWeakExpansionAuxiliaryPositivePairing`: `G`, `i`, `ν`, `I`, `I'`,
`ζ`, `ζ'`, `n`, the representation `B` of the Levi subgroup `M = M_I`, the compact open
subgroup `K` of `G(F)` with the Iwasawa decomposition for the minimal parabolic (`hPK`), the
compact open subgroup `Q`, the functional `x̌` with its fixedness hypothesis `hx`, the
auxiliary dual vector `ǔ = auxiliaryDualVector … x̌ hx`, the lower ambient group `L`, its
compact open subgroup `K'` with `L(F) = P(χ_s) K'` (`hK'`, `hPK'`), the lower test subgroup
`Q'`, the positive factor `F₊` and the negative factor `F₋` of the c-family on fixed compact
pictures (`cFactorOnCompact` for `ζ'` on `B` and for `-ζ'` on `B^∨`), the identification `δ`
of lower sections, the constant `γ = RationalDynamicSource.gammaReal (ζ') K hK`, and the
pairings `⟨·,·⟩_K` and `⟨·,·⟩_{K'}` (`compactPictureDualPairing`). A *lower test section* `t`
is a lower compact-picture section for the pullback of `B^∨` with `t(q) = dCLE(x̌)` for
`q ∈ Q'` (`ht`) and `t(k) = 0` for `k ∈ K'` outside `(P(χ_s) ∩ K') Q'` (`ht0`).

A *dual family for the average over `Q ∩ K`* is a triple of finite families: compact-picture
sections `u₁, …, u_r` of `Ind_P^G(B)`, linear forms `c₁, …, c_r` on these sections, and
compact-picture sections `b₁, …, b_r` of `Ind_P^G(B^∨)`, such that
`compactFixedAverage … Q B s = ∑ⱼ cⱼ(s) uⱼ` for every section `s` (`he`) and
`⟨s, bⱼ⟩_K = cⱼ(s)` for every `j` and `s` (`hb`). Here `compactFixedAverage` is the average
over `Q ∩ K` acting by right translation (module `CompactPictureNondegeneracy`). When the space
of `(Q ∩ K)`-fixed sections is finite-dimensional, `exists_compactFixed_dualFamily` (same
module) gives such a family whose members are fixed by `Q ∩ K`. The family does not involve
the parameter `z`.

## Statement

`sum_negativeFactor_dualFamily`: assume the hypotheses of
`compactPictureDualPairing_auxiliaryDualVector_lower` and
`compactPictureDualPairing_negativeFactor_auxiliaryDualVector`: `n ∈ K` (`hnK`), `Q ≤ K`
(`hQK`), the coefficient space of `ⁿB` nonzero, `ι_G(K') ⊆ K` (`hKL`), the convergence hypotheses `hD`, `hD'`, `hz`,
`h₀`, `h₂₀`, the squared-modulus identities `hδ`, `hδ₀`, admissibility `hA`, irreducibility
`hi₀`, `hi₁`, the splittings `hK₁₀`, `hK₂₁`, `hKs` of `K`, the outer test subgroup hypothesis
`hQo` and `hQK'`, `hKP`. Let `t` be a lower test section and `(u, c, b)` a dual family for the
average over `Q ∩ K`. Then for every compact-picture section `v` of `Ind_P^G(B)`,

`γ⁻¹ ∑ⱼ ⟨F₊(z) uⱼ, δ t⟩_{K'} · ⟨F₊(z) v, δ (F₋(z⁻¹) bⱼ)⟩_{K'} = ⟨F₊(z) v, δ t⟩_{K'}`.

## Proof

The proof applies `sum_dualIdentity_of_projection_pairing` (module
`RationalWeakExpansionAuxiliaryContinuation`) with these data:

- the pairing `βK = compactPictureDualBilin` at `K`, the projection `e = compactFixedAverage`
  over `Q ∩ K` and the dual family `(u, c, b)`;
- the linear form `Lt(s) = ⟨F₊(z) s, δ t⟩_{K'}`, the vector `y = ǔ`, the linear form
  `Φ(w) = ⟨F₊(z) v, δ (F₋(z⁻¹) w)⟩_{K'}` and the constants `mu = μ_K((P(ψ₊) ∩ K)(Q ∩ K))`,
  `mu' = μ_{K'}((P(χ_s) ∩ K') Q')` and `gam = γ`.

The hypotheses of `sum_dualIdentity_of_projection_pairing` hold as follows.

- Nondegeneracy of `βK` in the dual argument is `compactPicture_eq_zero_of_pairing_right`
  (module `CompactPictureNondegeneracy`), with the continuity of the Levi projection of the
  standard parabolic (`continuous_projection_standard`).
- `⟨s, ǔ⟩_K = ⟨e s, ǔ⟩_K`: the vector `ǔ` is fixed by `Q ∩ K` (`auxiliaryDualVector_eval_mul`,
  module `RationalWeakExpansionAuxiliaryDualVector`), and
  `compactPictureDualPairing_compactFixedAverage_left` moves the average to the fixed vector.
- `mu' ⟨e s, ǔ⟩_K = mu Lt(e s)`: `e s` is right invariant under `Q ∩ K`
  (`compactFixedAverage_mem`), and `compactPictureDualPairing_auxiliaryDualVector_lower` applies
  to it.
- `γ⁻¹ mu' Φ(ǔ) = mu Lt(v)` is `compactPictureDualPairing_negativeFactor_auxiliaryDualVector`.
- `mu ≠ 0` and `mu' ≠ 0` are `compactTestSupport_measure_ne_zero`. The subgroup `Q ∩ K` is
  open in `K` because `Q` is open, and `Q'` is open in `K'` by `isOpen_lowerTestSubgroup` with
  the continuity of `ι_G` (`continuous_lowerPointHom`).

`sum_dualIdentity_of_projection_pairing` first writes
`ǔ = ∑ⱼ (mu mu'⁻¹ Lt(uⱼ)) bⱼ` (`eq_sum_of_projection_pairing`). It then substitutes this into
`Φ` and cancels `mu`.
