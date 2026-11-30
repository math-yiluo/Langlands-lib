# Exact adjunction of the actual common-Levi integrals at irreducible parameters

This module proves the adjunction formula of Waldspurger, *La formule de
Plancherel pour les groupes p-adiques d'après Harish-Chandra* (2003), IV.1 (11)
(printed p. 283, PDF p. 49),
with constant one, for the actual (convergent) standard intertwining integrals
between two parabolic subgroups `P_G(ψ)` and `P_G(ψ')` with the common Levi
subgroup `levi χ`, at parameters where both normalized inductions are
irreducible.

## Setting

Let `F` be a nonarchimedean local field and `G` a connected reductive group
over `F` (`hG : IsConnectedReductive G`). Let `χ`, `ψ`, `ψ'` be cocharacters
`𝔾_m → G` whose centralizers agree (`hψ`, `hψ'`), so that the parabolic
subgroups `P_G(ψ) = M U_G(ψ)` and `P_G(ψ') = M U_G(ψ')` have the common Levi
subgroup `M = levi χ = Z_G(χ)(F)`. Let `A` be a smooth complex representation
of `M`, and let `z` range over the unramified characters of `M`; `A ⊗ z` is
the twist.

Fix a compact open subgroup `K` of `G(F)` (`K` open, `hK : IsCompact K`).

- **Measures of the integrals.** The forward integral `J_{ψ'|ψ}(z)` is the
  Library's `pairFamily χ K hK ψ hψ ψ' hψ' hδ A z`: an integral over the
  quotient `(U_G(ψ)(F) ∩ U_G(ψ')(F)) \ U_G(ψ')(F)` for the quotient measure
  `pairQuotientMeasure K hK ψ ψ'`. That measure is the one compatible with the
  Haar measure `radicalHaar ψ' K hK` on `U_G(ψ')(F)` and the Haar measure
  `pairIntersectionHaar K hK ψ ψ'` on the intersection, each of which gives
  mass one to the part of the group lying in `K`. The reverse integral
  `J_{ψ|ψ'}(z⁻¹)` on `A^∨` is `pairFamily χ K hK ψ' hψ' ψ hψ hδ' A^∨ z⁻¹`,
  normalized in the same way at the same `K`, with the roles of `ψ` and `ψ'`
  exchanged.
- **Factorizations.** The results that pass to the compact picture assume
  that `K` gives an Iwasawa factorization for both parabolic subgroups:
  `G(F) = P_G(ψ)(F) K` (`hψK`) and `G(F) = P_G(ψ')(F) K` (`hψ'K`). In the
  source, `K` is the special maximal compact subgroup of I.1 (printed p. 240),
  for which `G = PK` holds for every semistandard parabolic subgroup `P`; the
  restriction isomorphisms of IV.1 (printed p. 276) use this factorization.
  The Library's `CompactInductionPicture h K A` is defined for every open `K`,
  so these factorizations are explicit hypotheses here.
- **Pairing.** `compactPictureDualPairing` integrates the evaluation pairing
  of a section of the induction of `A` and a section of the induction of `A^∨`
  over `K` against the Haar probability measure of `K`. Both sides of the
  adjunction use the same probability measure on the same `K`.

## Definitions

- `actualReverseDual` (assumes `hG`, `hK`, the squared-modulus compatibility
  `hδ'` of the reverse pair, and `z⁻¹` in the full convergence domain of the
  reverse integral on `A^∨`) is the reverse actual integral `pairFamily` from
  `P_G(ψ')` to `P_G(ψ)` on the smooth contragredient `A^∨` at the inverse
  parameter `z⁻¹`, read through `dualInductionEquiv` as an intertwining map
  between the positive-Levi inductions of the smooth dual of the twist `A ⊗ z`.

## Results

- `actualReverseDual_compact` (assumes in addition `hψK` and `hψ'K`): under
  `dualCompactEquiv`, the map `actualReverseDual` is the compact family
  `compactFamily` of the reverse pair on `A^∨` at `z⁻¹`.
- `compactFamily_adjunction_of_irreducible`: in the setting above, with `K`
  compact open and `G(F) = P_G(ψ)(F) K = P_G(ψ')(F) K`, let `A` be nontrivial,
  let `z` lie in the full domain of convergence of the integral from `P_G(ψ)`
  to `P_G(ψ')`, let `z⁻¹` lie in the full domain of convergence of the reverse
  integral on `A^∨`, let both squared-modulus compatibilities `hδ`, `hδ'` hold,
  let the twist `A ⊗ z` be admissible and let both normalized inductions of
  `A ⊗ z` be irreducible. Then for every compact-picture section `s₀` of the
  source and every compact-picture section `s₁` of the contragredient target,

  `⟨J_{ψ'|ψ}(z) s₀, s₁⟩ = ⟨s₀, J_{ψ|ψ'}(z⁻¹) s₁⟩`

  for the compact pairing `compactPictureDualPairing` over `K` with its Haar
  probability measure, where both integrals carry the measures fixed by `K`
  as described above.

## Proof

Both sides are pairings of smooth vectors of normalized inductions:
`compactPictureDualPairing_dualInductionEquiv` identifies the compact pairing
with the smooth dual pairing through `leviInducedSmoothDualEquiv`; this
identification uses the factorizations `hψK` and `hψ'K` (restriction to `K`
is a bijection on sections). The forward integral gives an intertwining map
`T` between the two normalized inductions, and the reverse integral gives an
intertwining map `Φ` between the smooth duals of the target and of the source.

The fixed compact test vectors of the module `ActualCommonLeviContinuedTests`
give the same nonzero value `C` under the forward and the reverse integral
(`compactFamily_forwardTest_eq`, `compactFamily_reverseTest_eq`,
`compactAdjunctionTestValue_ne_zero`). Hence `T ≠ 0`; by irreducibility of
both normalized inductions `T` is bijective, so its smooth contragredient
identifies the two smooth duals. The smooth dual of the admissible irreducible
target is irreducible (`SmoothRep.isIrreducible_contragredient_iff`), so
Schur's lemma (`Schur.separableSmooth_scalarEndomorphism`) makes `Φ` a scalar
multiple `r` of the transpose of `T`. Evaluating on the test vectors gives
`C = r · C`, so `r = 1`, which is the adjunction for all sections.

Unlike the generic adjunction of `ActualCommonLeviV3UnitAdjunction`, the proof
needs no bijectivity of the reverse integral: it uses Schur's lemma on the dual
of the irreducible target.
