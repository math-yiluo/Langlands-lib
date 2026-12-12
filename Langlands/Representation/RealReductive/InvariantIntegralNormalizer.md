# The invariant integral under the normalizer and under a change of positive system

Let `R` have connected real points (`hR : R.IsConnectedRealPoints`), `𝔥` a θ-stable Cartan
subalgebra (`hh : R.IsThetaStableCartan 𝔥`) with Cartan subgroup `H = cartanSubgroup 𝔥` of `⁰G`,
`P` a positive system of roots, `ν` a measure on `H\⁰G` compatible with Haar measures `μ` on `⁰G`
and `μH` on `H`, and

`F_f^P(h, z) = ε_R^P(h) · Δ^P(h, z) · ∫_{H\⁰G} f(x⁻¹ h x) dν(H x)`

the invariant integral `R.invariantIntegral 𝔥 P ν f` on the ρ-cover `H̃_P = rhoCover 𝔥 P`
(module `InvariantIntegral`), with `Δ^P(h, z) = z ∏_{α ∈ P} (1 − ξ_α(h)⁻¹)` the Weyl denominator
and `ε_R^P` the sign of the real roots. The module proves the algebraic clauses of part (c) of
`InvariantIntegralRegularityStatement` (Bouaziz 1994, §3.3, formula (*), printed p. 581), and
collects them in `invariantIntegral_normalizer_clauses`, whose conclusion is, word for word, the
conjunction of the last two clauses of that statement for fixed `R`, `𝔥`, `P`, `d`, `μ`, `μH`,
`ν`. For `n` in the normalizer `N` of `H` in `⁰G`, `n · P` is the image of `P` under
`normalizerTransport hI hh n` (module `CartanRootTransport`), where
`hI = connectedRealPointsInnerType _ _ R hR`; the Library lemma
`isConjugatePositiveSystem_iff_eq_image_normalizerTransport` identifies it with the `P'` of
`IsConjugatePositiveSystem 𝔥 n P P'`.

## The imaginary signature

- `eq_of_isConjugatePositiveSystem_of_mem_cartanSubgroup`, `imaginarySignature_eq_one_of_mem_cartanSubgroup`:
  for `g ∈ H`, `Ad(g)` is the identity on `𝔥` (`mem_cartanSubgroup`), so `g · P = P` and
  `ε_I(P, g · P) = (−1)^0 = 1`.
- `imaginarySignature_image_normalizerTransport_eq`: `ε_I(Q, n · Q) = ε_I(P, n · P)` for positive
  systems `P`, `Q` and `n ∈ N`. Writing `ε_I` as a product of `imaginaryRootSign` over
  `P' \ P` (`imaginarySignature_eq_prod`), the proof uses only the cocycle identity
  `prod_sdiff_mul_prod_sdiff` of the module `RhoCoverWeylTranslate` three times and the
  invariance of `imaginaryRootSign` and of set differences under `n`
  (`imaginaryRootSign_normalizerTransport`, `prod_image_sdiff_normalizerTransport`): both sides
  equal `∏_{P \ Q} · ∏_{n·P \ P} · ∏_{Q \ P}`, and `∏_{P \ Q} · ∏_{Q \ P} = 1`.

## The normalizer

- `cartanConj_mem_rhoCover_iff`: `(n⁻¹ h n, z)` lies in `H̃_P` exactly when `(h, z)` lies in
  `H̃_{n·P}`; `isRealCartanRoot_normalizerTransport_iff`: `n` maps real roots to real roots;
  `realRootSign_image_normalizerTransport`: `ε_R^{n·P}(h) = ε_R^P(n⁻¹ h n)`;
  `weylDenominator_cartanConj`: `Δ^P(n⁻¹ h n, z) = Δ^{n·P}(h, z)`. All follow from
  `ξ_{n·α}(h) = ξ_α(n⁻¹ h n)` (`cartanConj`, module `RhoCoverWeylTranslate`).
- `cartanOrbitalIntegral_normalizer_invariant`: the orbital integral at `n⁻¹ h n` equals the orbital
  integral at `h`. The map `H x ↦ H n x` of `H\⁰G` is the composite of the map
  `H x ↦ H n x n⁻¹` induced by the automorphism `zeroGroupConj n : x ↦ n x n⁻¹` of `⁰G`, which
  preserves `H`, and of the right translation by `n`. By `IsCompatible.map_quotientAutomorphism`
  (module `QuotientAutomorphismProof`) the first map multiplies `ν` by the ratio of the Haar
  moduli of the automorphism on `H` and on `⁰G`. Both moduli are `1`: on `⁰G` because a Haar
  measure of `⁰G` is also right invariant (`isMulRightInvariant_zeroGroup_haar`), hence preserved
  by conjugation; on `H` because a power `n^k` lies in `H` (the Weyl group `N/H` is finite,
  `finite_cartanWeylGroup_of_thetaStable`, module `CartanWeylFinite`) and `H` is abelian
  (`commute_of_mem_cartanSubgroup`), so the `k`-th iterate of the automorphism is the identity on
  `H`, and `mulEquivHaarChar_eq_one_of_iterate` (module `PeriodicQuotientAutomorphism`) applies. The right translation preserves `ν` by
  the field `right_invariant` of `IsCompatible`. The integrand `f(x⁻¹ n⁻¹ h n x)` is the
  composite, which gives the identity.
- `rhoCoverExtend_invariantIntegral_cartanConj`: `F_f^P(n⁻¹ h n, z) = F_f^{n·P}(h, z)` for
  `(h, z) ∈ H̃_{n·P}`, the left side being the extension by zero `rhoCoverExtend` evaluated at a
  point of `H̃_P` (`rhoCoverExtend_coe`); it is the product of the three transport identities
  above.

## Change of positive system

`invariantIntegral_eq_mul_rhoCoverTransfer`: for any two positive systems `P`, `P'` and
`x = (h, z) ∈ H̃_{P'}`,

`F_f^{P'}(x) = ε_I(P, P') · ε_{RC}(h) · F_f^P(x')`,  `x' = (h, z ∏_{α ∈ P \ P'} ξ_α(h))`,

where `x' = rhoCoverTransfer 𝔥 P' P x` lies in `H̃_P` by `prod_mul_prod_sdiff_sq` and
`ε_{RC} = realComplexSign 𝔥 P P'`. The orbital integral is the same on both sides, so the identity
is one between the sign and denominator factors. Both products over `P'` and over `P` are split
along `P ∩ P'` (`Finset.prod_inter_mul_prod_sdiff`); the products over `P' \ P` are rewritten as
products over `P \ P'` of the negated root (`prod_sdiff_eq_prod_sdiff_neg`, since
`−(P \ P') = P' \ P`), and `mul_prod_mul_mul_prod_eq` reduces the claim to a pointwise identity
for each `α ∈ P \ P'`, proved by cases:

- the denominators always satisfy `1 − ξ_{−α}(h)⁻¹ = −ξ_α(h)(1 − ξ_α(h)⁻¹)`
  (`one_sub_cartanRootCharacter_neg_inv`), with `ξ_{−α} = ξ_α⁻¹`;
- for a real root `α`, `ξ_α(h)` is real (`cartanRootCharacter_im_eq_zero`: the root space `𝔤_α`
  is one-dimensional and contains a vector `1 ⊗ W` with `W ∈ 𝔤`,
  `tmul_mem_cartanRootSpace_of_im_eq_zero`), so the change of the real-root sign
  (`realRootSign_eq_prod`, `sign_one_sub_cartanRootCharacter_neg_inv`,
  `sign_cartanRootCharacter_neg`) is the factor `sign ξ_α(h)` of `ε_{RC}`;
- for an imaginary root, the factor `−1` is the one of `ε_I`; for a complex root, it is the
  factor `−1` of `ε_{RC}`.

The negation lemmas `IsCartanPositiveSystem.isRealCartanRoot_neg_iff` and
`IsRealCartanRoot.not_isImaginaryCartanRoot`, and the sign lemmas `coe_sign_prod`,
`neg_one_pow_card_filter`, serve this computation.

## Assembly

`invariantIntegral_normalizer_clauses` takes `g` in the normalizer and `P'` with
`IsConjugatePositiveSystem 𝔥 g P P'`, rewrites `P' = n · P` for `n = ⟨g, hg⟩`, and applies
`imaginarySignature_image_normalizerTransport_eq`, `rhoCoverExtend_invariantIntegral_cartanConj`
and `invariantIntegral_eq_mul_rhoCoverTransfer` (with `n · P` positive by
`isCartanPositiveSystem_image_normalizerTransport`). The first clause, `ε_I = 1` on `H`, is
`imaginarySignature_eq_one_of_mem_cartanSubgroup`.

The module proves no analytic clause of `InvariantIntegralRegularityStatement`: neither the
convergence, the smooth extensions and the Schwartz bounds of (a) and (c), nor the compact support
of (b).

## Reference

- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. École Norm.
  Sup. (4) 27 (1994), §3.3, formula (*), printed p. 581.
