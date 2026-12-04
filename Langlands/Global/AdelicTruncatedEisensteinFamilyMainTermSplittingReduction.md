# Reduction of the main-term splitting to its inputs

`Langlands.Global.localTruncatedEisensteinFamilyMainTermSplitting_of` proves
[`LocalTruncatedEisensteinFamilyMainTermSplittingReductionStatement`](AdelicTruncatedEisensteinFamilyMainTermSplittingReductionStatement.md).
The theorem takes proofs of five propositions as inputs and derives
`LocalTruncatedEisensteinFamilyMainTermSplittingStatement`. That proposition states the splitting
`E_Q = M_Q + ℰ_Q` of the constant terms of two Eisenstein families, the exponents of the three
cross pairs of parts, and the identity `J_1(T, 0) = M(T)` for the main part.

## The five propositions used

- `EisensteinGenericConstantTermPartsStatement` (module
  [`Langlands.Global.AdelicEisensteinGenericConstantTermPartsStatement`](AdelicEisensteinGenericConstantTermPartsStatement.md))
  gives
  for one Eisenstein family, the splitting (12) of E. Lapid, *On Arthur's asymptotic inner product
  formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), printed p.322. It gives
  `E(λ)_Q = M_Q + ℰ_Q`, with `M_Q` an explicit sum of continued relative Eisenstein series
  `Erel SQ S t a (w_t λ)`. It also gives the exponents of the parts along every `P_S ⊆ Q`, with
  the bounds of Lapid's Corollary 2 (printed p.323). The common source domain ensures
  `w_t λ ∈ DR SQ S t a` for every nested summand. In that domain and for `S = SQ`, the
  continued series is the twist `ψ_{w_t λ}` of the square-integrable form `ψ S t a`.
- `RegularizedTruncatedInnerProductBasicStatement` (module
  [`Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement`](AdelicRegularizedTruncatedInnerProductBasicStatement.md)):
  for `T` regular enough, the values of the regularized integrals `I_Q(φ, ψ, τ̂_Q, T, ω)` are
  unique and sesquilinear in finite linear combinations (Lapid §5.2, printed p.320).
- `RegularizedTruncatedInnerProductFactorizationStatement` (module
  [`Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationStatement`](AdelicRegularizedTruncatedInnerProductFactorizationStatement.md)):
  if `φ` and `ψ` transform under `A_Q` by characters, then `I_Q` factors through the Levi
  integral. The factor is `(−1)^{|Δ_0 ∖ SQ|} vol(𝔞_Q^G / L_Q) e^{⟨x, T − T_G⟩} / ∏ ⟨x, α^∨⟩`,
  with `x` the pair exponent at the twist `ω`. In Lapid's display of the summands of
  `J_1(T, ω)` this is `wλ + w'λ̄' + ω` (§5, printed pp.319–320, and §7, printed p.324). The
  reduction uses the factorization only at `ω = 0`.
- `LeviRegularizedTruncatedInnerProductSquareIntegrableStatement` (module
  [`Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableStatement`](AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableStatement.md)):
  for twists of square-integrable forms, the regularized Levi integral at `ω = 0` is the inner
  product `(ψ, ψ')_Q` (Lapid §5.2, printed p.320).
- `EisensteinRegularizedPairingVanishingStatement` (module
  [`Langlands.Global.AdelicEisensteinRegularizedPairingVanishingStatement`](AdelicEisensteinRegularizedPairingVanishingStatement.md))
  applies Lapid's Proposition 5 (printed p.323) on the Levi `M_Q`. If `P_{S₁}` or `P_{S₂}` is properly
  contained in `Q`, the regularized Levi integral of the two continued relative Eisenstein
  series vanishes at `ω = 0` outside its exceptional set and within the two holomorphy domains.
  The exceptional set has closed trace and dense complement on parameter pairs with equal
  central components. The bound required of `T` is uniform over the retained pairs of each
  compact parameter set.

The proof also uses the published theorem `nestedExponentPairing` (module
[`Langlands.Global.AdelicNestedExponentPairingProof`](AdelicNestedExponentPairingProof.md)),
`weylParameter_parameterConj` (module
[`Langlands.Global.LocalWavePacketMainTermWeylSets`](LocalWavePacketMainTermWeylSets.md)), and
five supporting modules:
[`AdelicTruncatedEisensteinFamilyMainTermSplittingExponents`](AdelicTruncatedEisensteinFamilyMainTermSplittingExponents.md),
[`AdelicTruncatedEisensteinFamilyMainTermCentralPairing`](AdelicTruncatedEisensteinFamilyMainTermCentralPairing.md),
[`AdelicTruncatedEisensteinFamilyMainTermCompact`](AdelicTruncatedEisensteinFamilyMainTermCompact.md),
[`AdelicTruncatedEisensteinFamilyMainTermEquivariance`](AdelicTruncatedEisensteinFamilyMainTermEquivariance.md)
and
[`AdelicTruncatedEisensteinFamilyMainTermHyperplanes`](AdelicTruncatedEisensteinFamilyMainTermHyperplanes.md).

## General lemmas

- `sesquilinear_finset_of_fin`: let a relation `Reg φ ψ v` be compatible with linear
  combinations `∑_a c_a φ_a`, `∑_b c'_b ψ_b` indexed by `Fin m`, `Fin m'`, with value
  `∑_a ∑_b c_a conj(c'_b) v_{ab}`. Then it is compatible with combinations indexed by finite sets
  of any types. The proof transports the sums along `Finset.equivFin`.
- `sum_eq_sum_sigma_fiber`: a sum over a finite set `s` of pairs `⟨i, x⟩` equals the sum over the
  fibre `{⟨i₀, x⟩}`, provided the fibre lies in `s` and the summand vanishes on the other elements
  of `s`.
- `exists_complexParameterPairing_bound`: for a linear isomorphism `e₀` of `X^*(P) ⊗ ℂ` onto
  `ℂ^m`, there are constants `C_H ≥ 0` with `|⟨w, H⟩| ≤ C_H ‖e₀ w‖` for all `w`. This is the
  operator norm bound of a linear form on a finite-dimensional space.
- `exists_norm_parameterRestrict_imaginaryParameter_le`: on a compact set of coordinates,
  `‖e₀((i e(x₁))|_Q)‖` is bounded, because it is a continuous function of `x₁`.
- `complexParameterPairing_shifted_pairExponent`: for real `ρ` (`conj ρ = ρ`),
  `⟨(x₁ + ρ) + conj(x₂ + ρ) − 2ρ, H⟩ = ⟨x₁, H⟩ + conj⟨x₂, H⟩`.
- `card_le_and_le_of_sum_succ_le`: if `∑_j (deg_j + 1) ≤ k` over `Fin n`, then `n ≤ k` and
  every `deg_j ≤ k`. This converts the multiset bound of Lapid's Corollary 2 (each exponent
  counted `deg + 1` times) into the bounds `bnd` and `nd`.
- `abs_truncatedInnerProductExponent_im_le`: the one-sided exponent
  `⟨ν − ρ_S, (X − X_G)_S⟩` is the pairing of the restriction `(ν − ρ_S)|_T` with the functional
  of `X − X_G`. Hence its imaginary part is at most `C_H ‖e₀((ν − ρ_S)|_T)‖` for that
  functional `H`.

## Proof of `localTruncatedEisensteinFamilyMainTermSplitting_of`

Write `𝓕` for the standard parabolic family of the maximal split torus,
`λ = i e(x.1)` and `λ' = i e'(x.2)` for the imaginary
parameters of `x ∈ C`, and `w_t`, `w'_{t'}` for the Weyl maps `weylParameter l_J (cw S t) (π S)`
and `weylParameter l_{J'} (cw' S t') (π S)`.

**The compact subgroup.** `K` is the subgroup given by `exists_mainTermSplittingCompact`. It is
maximal compact and Iwasawa compact for every standard parabolic. It is compatible with the
positive tori and is maximal compact in every standard Levi of `𝓕`. The last property is the
one the constant-term parts statement needs.

**The parts.** `EisensteinGenericConstantTermPartsStatement` is applied to both families. It returns the
bounds `kb`, `kb'`, the finite sets `AM`, `AE`, `AM'`, `AE'` of real parts of exponents, the
norms `e0`, `e0'`, and the continued relative series `Erel`, `Erel'` with their holomorphy
domains. The splitting holds when the source parameter belongs to the corresponding open
dense domain `good` or `good'` and its imaginary parameter lies in `DE ∩ DM` or `DE' ∩ DM'`.

**Equal central components.** `Y` is the set of `x` with `e(x.1)|_T − e'(x.2)|_T` in the real
root span. The real Weyl maps are linear equivalences (`realWeylParameter_bijective`), and they
do not change central components (`restrictToTorus_realWeylParameter_sub_mem`). Hence `Y` is also
the equal-central set for the transported coordinates `w_t ∘ e`, `w'_{t'} ∘ e'`. These are the
coordinates in which the vanishing statement is applied. Lapid takes
`(λ, λ') ∈ i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*` (Proposition 1, printed p.313), where both central
components are zero. The target's locus `Y` also allows a common nonzero central component.

**The excluded set `Z`.** The union includes the following two finite families.

- `Zv SQ S₁ S₂ t t' a b`: for `S₁, S₂ ⊆ SQ` not both equal to `SQ`, the exceptional set of
  `EisensteinRegularizedPairingVanishingStatement` for the pair `Erel SQ S₁ t a`,
  `Erel' SQ S₂ t' b` in the coordinates `w_t ∘ e`, `w'_{t'} ∘ e'`; the empty set otherwise.
- `Zh SQ S₁ S₂ t t' α`: for `S₁ ⊆ SQ` and `α ∉ SQ`, the set where
  `⟨w_t λ, ((α^∨)_{SQ})_{S₁}⟩ + conj⟨w'_{t'} λ', ((α^∨)_{SQ})_{S₂}⟩ = 0`
  (`mainTermHyperplane_closed_dense`); the empty set otherwise.

The union also includes the two inverse images of the complements of `good` and `good'`,
using the corresponding source coordinate projection followed by `e` or `e'`.
`mainTermEqualCentre_projections` and `closed_dense_compl_preimage_on` give each excluded
set a closed trace and dense complement on `Y`. Each source domain supplies membership
in every applicable `DR` after Weyl transport on its own side, including when there are
no summands on the other side. The two finite families also have closed traces with dense
complements on `Y`. So does their union with the two coordinate exclusions
(`subset_closure_diff_iUnion`, `closed_dense_compl_union`). This gives the density of `Y ∖ Z`
in `Y` claimed by the target.

**The constants.** `c₀ = max c₀b (max c₀s (∑_q |c₁ q|))`. Here `c₀b` and `c₀s` are the
thresholds of the basic and square-integrable statements, and `c₁ q` is the threshold of the
vanishing statement on the original compact set `C` for the index `q`. The thresholds apply to
all the retained pairs. The set `A₀` is the image of
`AM × AE' ∪ AE × AM' ∪ AE × AE'` under `(a₁, a₂) ↦ a₁ + a₂`. Each element is a nonpositive
combination of simple roots. It is nonzero because one summand comes from an `ℰ`-part, and a
nonzero element of the cone is not cancelled by another
(`simpleRootNegativeCone_add_ne_zero`, `simpleRootNegativeCone_add`). The bound is
`bound₀ X = C_H (Rb + kb) + C'_H (Rb' + kb')`, where `H` is the functional of `X − X_G`, the
constants `C_H`, `C'_H` come from `exists_complexParameterPairing_bound`, and `Rb`, `Rb'`
bound `‖e0(λ|_T)‖`, `‖e0'(λ'|_T)‖` on `C`. Finally `bnd = nd = max kb kb'`.

**Items 1 and 2.** Fix `x ∈ C ∖ Z` at which no `denom S t t' λ λ'` vanishes. The automorphy of
`E(λ)` and `E'(λ')` comes from the parts statement. The main part is

`M_Q = ∑_S ∑_{t : S ⊆ SQ, t reduced} ∑_a coeff S t a λ • Erel SQ S t a (w_t λ)`,

where "reduced" is the positivity condition on `SQ ∖ S` used in the parts statement. The
remainder is `ℰ_Q = E(λ)_Q − M_Q`, and likewise for the second family. The exponent data along
each `P_S ⊆ Q` are those of the parts statement. `card_le_and_le_of_sum_succ_le` bounds their
number and degrees by `kb`, and `HasPolynomialOrbit.mono` raises the degree bound to `nd`. For
a cross pair with real parts `a₁`, `a₂`, the real part of
`truncatedInnerProductExponent … S ν₁ ν₂` is `a₁ + a₂ ∈ A₀`
(`truncatedInnerProductExponent_re_eq_add`). Its imaginary part is the difference of the two
one-sided imaginary parts (`truncatedInnerProductExponent_im_eq_sub`). Each of these is bounded
by `abs_truncatedInnerProductExponent_im_le` and the ball bound `Rb + kb` of the parts
statement.

**Item 3.** Fix `T` with `α(T) > c₀` for all simple roots `α`. The terms of `M_Q` are indexed by
the pairs `p = ⟨S, t, a⟩` with `S ⊆ SQ` and `t` reduced, and those of `M'_Q` by
`p' = ⟨S', t', b⟩`. Let `V_Q(p, p')` be the regularized value
`regularizedTruncatedInnerProduct … SQ T (φ_p) (ψ_{p'}) 0`. By the uniqueness part of the
basic statement, `V_Q(p, p') = v` whenever `HasRegularizedTruncatedInnerProduct … 0 v` holds.

- *Pairs with `S ≠ SQ` or `S' ≠ SQ`.* By
  `relativeImaginaryContinuation_splitCentre_mul_of_eq`, each term transforms under `A_Q` with
  exponent `z + ρ_Q`, where `z = nestedExponentRestrict (w_t λ)`. The `_of_eq` form is needed
  because `𝓕.finsetIndex SQ` equals the index of `SQ` but is not definitionally equal to it.
  The source domains give both memberships in the relative holomorphy domains needed for
  split-center equivariance, summand automorphy and the Levi value `0` outside `Zv`.
  `complexParameterPairing_shifted_pairExponent` and `nestedExponentPairing` turn the
  denominator factors of the factorization into
  `⟨w_t λ, ((α^∨)_Q)_{S}⟩ + conj⟨w'_{t'} λ', ((α^∨)_Q)_{S'}⟩`. These are nonzero since
  `x ∉ Zh`. The factorization statement then gives the value `(…) · 0 = 0`.
- *Pairs with `S = S' = SQ`.* At the transported points of the relative holomorphy domains,
  the terms are the twists `ψ_{w_t λ}` and `ψ'_{w'_{t'} λ'}`. They
  transform under `A_S` with exponents `w_t λ + ρ_S` and `w'_{t'} λ' + ρ_S`
  (`parameterTwist_splitCentre_mul`). Their Levi value is the inner product
  `(ψ S t a, ψ' S t' b)_S` (square-integrable statement). By
  `complexParameterPairing_shifted_pairExponent`, `weylParameter_parameterConj` and
  `complexParameterPairing_parameterConj`, the pair exponent pairs with every `H` like
  `Λ S t t' λ λ'`. The denominator is therefore `denom S t t' λ λ'`, which is nonzero by
  hypothesis. Since `x ∈ Y`, `complexParameterPairing_weylParameter_sub_levelProjection` replaces
  `T − T_G` by `T` in the exponential. The factorization statement gives the value
  `(−1)^{|Δ_0 ∖ S|} vol · e^{⟨Λ, T_S⟩} (ψ, ψ')_S / denom S t t' λ λ'`.

By the sesquilinearity part of the basic statement (through `sesquilinear_finset_of_fin`), the
value of `I_Q(M_Q, M'_Q)` at `ω = 0` is
`v_Q = ∑_p ∑_{p'} coeff_p · conj(coeff'_{p'}) · V_Q(p, p')`. The alternating sum over `SQ` is
rewritten as a sum over the standard indices `S` with `SQ = S`. In the summand of `S`, the pairs
`p`, `p'` whose first component is not `S` contribute `0`. The double sum then collapses to the
fibres over `S` (`sum_eq_sum_sigma_fiber`, used once for each side). In that fibre the reducedness
condition is empty, so every `(t, a)` and every `(t', b)` occurs. The signs cancel:
`(−1)^{|Δ_0| − |S|} (−1)^{|Δ_0 ∖ S|} = 1`, because `|Δ_0 ∖ S| = |Δ_0| − |S|`
(`Finset.card_sdiff_of_subset`). Rearranging the finite sums gives `mainTerm T λ λ'`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9).

- §6, (12) and (13), p.322, Lemma 6, p.322, and Corollary 2, p.323 give the splitting of the constant
  term and the exponents of its parts, used through `EisensteinGenericConstantTermPartsStatement`.
- §6, Proposition 5, p.323: the vanishing used for the pairs with `P_{S₁}` or `P_{S₂}` properly
  contained in `Q`.
- §5, pp.319–320, and §7, p.324: the factorization of `I_Q` through the Levi integrals, and the
  computation of `J_1(T, ω)` as a sum over `Q`, `w`, `w'`, whose value at `ω = 0` is the main
  term `M(T)`. The proof above follows this computation. It separates the pairs of terms
  with `S = S' = SQ` from the others, and excludes the parameters at which a denominator of a
  vanishing term is zero. Lapid's "general position" is made explicit as the set `Z`.
