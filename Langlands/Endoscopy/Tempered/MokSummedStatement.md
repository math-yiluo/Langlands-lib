# The restricted summed comparison of Mok, Proposition 7.4.1

Module: `Langlands.Endoscopy.Tempered.MokSummedStatement`. Statement:
`Langlands.Endoscopy.Tempered.MokSummedStatement`.

## Source

Mok, *Endoscopic classification of representations of quasi-split unitary groups*
(arXiv:1206.0882v5):

- §7.4, the three cases (7.4.1)–(7.4.3), Proposition 7.4.1 with the identities (7.4.5)
  and (7.4.6), and Remark 7.4.2;
- Propositions 6.2.1 ((6.2.1)–(6.2.8), the identity (6.2.2) and its constant
  `c = 1/2^{q+r-t+1}`) and 6.2.2 ((6.2.9)–(6.2.14), the identity (6.2.10));
- Propositions 6.4.4 and 6.4.5 (the vanishing argument, with the companion term
  (6.4.21) and its positivity (6.4.22));
- the proof of Proposition 5.7.4 ((5.7.12)–(5.7.15), (5.7.22)) and Corollary 5.7.5
  ((5.7.23)).

Mok proves Proposition 7.4.1 by citing these results for a globalization `(Ġ, φ̇)` of
the local data, whose global component group is identified with the local one by the
isomorphism `x ↦ ẋ` of (7.3.5). Since `φ̇` is generic, the sign character `ε^Ġ_φ̇` and
the element `s_φ̇` are trivial.

## The objects

The global terms of a pair are a `ComponentTerms` record `C` (module
`Langlands.Endoscopy.Tempered.ComponentSum`): the component group `𝒮_φ̇`, its elliptic
set, the sign character, `s_φ̇`, the global test functions `H̃(Ġ)`, and the linear
forms `op x f = ḟ_Ġ(φ̇, x)` and `endo x f = ḟ'_Ġ(φ̇, x)`. The local component groups
`Case1 q r`, `Case2 r`, `Case3 r` (more generally `Components odd`), the elliptic set
`ell1 q r`, the subgroup `levi odd = 𝒮_{φ_M}` and the predicate `IsTorsor` come from
`Langlands.Endoscopy.Tempered.MokComponents`; the place data `PlaceExpansion`, the
spectral side `SpectralSide` and the input `SupplementaryVanishing` from
`Langlands.Endoscopy.Tempered.SupplementaryVanishing`; `SummedOn` from
`Langlands.Endoscopy.Tempered.ComponentLocalization`.

In the namespace `Langlands.Endoscopy.Tempered.MokSummed`:

- `GlobalFamilies C`: the compatible families `F = {f^* ∈ H̃(G^*)}` (`Fam`), the
  function `f ∈ H̃(G)` of a family (`member`; every `f` occurs, `embeds`), the finite
  set `Ẽ_simp(N)` (`Gs`), the constants `ι̃(N, G^*)` (`iota`) and the distributions
  `tr R^{G^*}_{disc,ψ^N}(f^*)` (`trR`). `spectral` is the spectral side with one piece
  `ι̃(N, G^*) tr R^{G^*}_{disc,ψ^N}(f^*)` for each `G^*`, the left side of (6.2.2);
  `spectralWith extra` adds the piece `extra`.

- `EllipticPair q r`: case (1) with `1 ≤ q ≤ r` and `r > 1`, the setting of
  Proposition 6.2.1. Fields: `C` with `C.Generic`; the isomorphism
  `loc : Case1 q r ≃* C.S` of (7.3.5), carrying `ell1 q r` onto `C.ell`; the families
  `Q` with `ι̃(N, G^*) = 1/2` for both `G^*`; the identity (6.2.2)

  `∑_{G^*} ι̃(N, G^*) tr R^{G^*}_{disc,φ̇^N}(f^*) = c ∑_{x ∈ 𝒮_{φ̇,ell}} ε(x) (f'_G(φ̇, s x) - f_G(φ̇, x))`

  with `c = 1/2^{q+r-t+1}`, `t = tIndex q r`; and at a place `v` the data `P` with
  `Factorizes`, `Expands`, `TrivialOnlyAtOne`, `Regular C.ell` (Mok (6.4.1)(c)) and
  `SupplementaryVanishing` (Mok, Proposition 4.3.9) for the spectral side.

- `DoubledPair`: case (1) with `q = r = 1`, `φ̇^N = 2φ̇_1`, the setting of
  Proposition 6.2.2. Besides `C`, `loc : Case1 1 1 ≃* C.S` (so `C.ell = {x_1}`) and
  `Q`, it carries the companion pair `(Ġ^∨, φ̇^∨)`: its terms `Cv` with `Cv.Generic`,
  the isomorphism `locV : Case2 1 ≃* Cv.S` (the component group of
  `S_{φ̇^∨} = Sp(2, ℂ)` is trivial), the function `f^∨ = memberV F` of a family (every
  `f^∨` occurs), the linear form `leviTerm f^∨ = (f^∨)_{M^∨}(φ̇_{1,M^∨})` of the
  Siegel Levi subgroup `M^∨`, and the descent
  `(f^∨)'_{G^∨}(φ̇^∨, x^∨_1) = (f^∨)_{M^∨}(φ̇_{1,M^∨})` (`descent`). The identity (6.2.10)
  is

  `∑_{G^*} ι̃(N, G^*) tr R^{G^*}_{disc,φ̇^N}(f^*) + (1/8)((f^∨)_{M^∨}(φ̇_{1,M^∨}) - f^∨_{G^∨}(φ̇^∨, x^∨_1)) = (1/8) ∑_{x ∈ 𝒮_{φ̇,ell}} ε(x) (f'_G(φ̇, s x) - f_G(φ̇, x))`,

  and `SupplementaryVanishing` is assumed for the spectral side including the companion
  term (6.4.21), which is a nonnegative combination of characters by (6.4.22). Mok's
  display (6.2.10) omits the factor `ι̃(N, G^*) = 1/2` in front of the distributions
  `tr R^{G^*}_{disc,ψ^N}`; substituting (6.2.11)–(6.2.14) into (6.2.3), as in Mok's
  proof, produces it, as in (6.2.2). The vanishing conclusions do not depend on this
  factor.

- `ExceptionalPair odd`: cases (2) and (3), a global pair as in (5.7.12) or (5.7.13),
  with `loc : Components odd ≃* C.S`, the distributions `zeroS f = 0S^G_{disc,ψ^N}(f)`
  and `trR f = tr R^G_{disc,ψ^N}(f)`, the coefficients `i_ψ(x) = -1/4` (5.7.15), the
  expansion (5.7.14)

  `0S^G_{disc,ψ^N}(f) - tr R^G_{disc,ψ^N}(f) = |𝒮_ψ|^{-1} ∑_{x ∈ 𝒮_ψ} ε(x) i_ψ(x) (f_G(ψ, x) - f'_G(ψ, s x))`,

  and the vanishing `tr R^G_{disc,ψ^N} = 0` (5.7.22) and `0S^G_{disc,ψ^N} = 0`
  established in the proof of Proposition 5.7.4.

## The conclusions

- `EllipticPair.Conclusion`: `SummedOn C C.ell` (the signed sum over `𝒮_{φ̇,ell}`
  vanishes on every `f`; for generic terms it is
  `∑_{x ∈ 𝒮_{φ̇,ell}} (f'_G(φ̇, x) - f_G(φ̇, x)) = 0`, endoscopic term first; and every
  restricted comparison localized at `𝒮_{φ̇,ell}` satisfies `Summed`); the identity
  (7.4.5) indexed by the local set, `∑_{x ∈ 𝒮_{φ,ell}} (ḟ'_Ġ(φ̇, ẋ) - ḟ_Ġ(φ̇, ẋ)) = 0`;
  the vanishing of every `tr R^{G^*}_{disc,φ̇^N}` (Proposition 6.4.4); and Remark 7.4.2:
  `𝒮_{φ̇,ell}` is a torsor under the image of `𝒮_{φ_M}`.
- `DoubledPair.Conclusion`: the same for `q = r = 1`, together with the vanishing of the
  companion term (6.4.21) for every `f^∨` (Proposition 6.4.5), `SummedOn Cv univ` and
  the identity `∑_{x ∈ 𝒮_{φ^∨}} (ḟ^∨'(φ̇^∨, ẋ) - ḟ^∨(φ̇^∨, ẋ)) = 0` for the companion
  pair.
- `ExceptionalPair.Conclusion`: (5.7.23), `∑_{x ∈ 𝒮_ψ} ε(x) (f_G(ψ, x) - f'_G(ψ, s x)) = 0`
  in Mok's order (operator term first); `SummedOn C univ`; the identity (7.4.6) indexed
  by the whole local group, `∑_{x ∈ 𝒮_φ} (ḟ'_Ġ(φ̇, ẋ) - ḟ_Ġ(φ̇, ẋ)) = 0`; and Remark 7.4.2:
  the whole group is a torsor under the image of `𝒮_{φ_M}`.

`MokSummedStatement` asserts these conclusions for every `EllipticPair q r`, every
`DoubledPair`, every `ExceptionalPair (odd2 r)` with `r ≥ 2` (case (2); for `r = 1`
the pair is the companion pair of a `DoubledPair`, Mok's proof of Proposition 5.7.4
excluding it), and every `ExceptionalPair (odd3 r)` with `r ≥ 1` (case (3)).

## Scope

The inputs are the global identities (6.2.2), (6.2.10), (5.7.14) with (5.7.15), the
vanishing (5.7.22), and, at the place `v`, the factorization, the expansions, the
condition (6.4.1)(c) and the conclusion of Proposition 4.3.9; neither `Summed` nor the
vanishing of the elliptic sum is assumed. The construction of the global data
(Proposition 7.3.1), the stabilization that produces the inputs, the degree `N` and the
choice of the family (7.4.4) are not formalized: they enter only through these inputs
and the shape of the component groups. The passage from the global identities to
pure local tests is separate.
