# Reduction of the infinity-to-infinity local Fourier vanishing

This module reduces `LocalFourierInfinityInfinityVanishingStatement`, Laumon (1987),
(2.5.4), printed p. 167, to four premises. The Prop-valued
`LocalFourierInfinityInfinityVanishingReductionStatement` says that

- `FourierLocalRankStatement` (the generic rank formula, Laumon Proposition (2.3.1.1), p. 158),
- `FourierInfinityStationaryPhaseStatement` (stationary phase at infinity,
  Laumon Proposition (2.3.3.1), p. 161),
- `LocalFourierInfinityFactorsStatement` (the two local chart comparisons, defined here),
- `LocalFourierTameVanishingStatement` (the tame local rank formula, Laumon (2.5.3), pp. 165–167)

together imply `LocalFourierInfinityInfinityVanishingStatement`, all in the same universe.
The theorem `localFourierInfinityInfinityVanishingReduction` proves this implication. It
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. This file does not
prove the four premises.

## The chart premise

`infiniteFourierVanishingStalk ℓ ψ K x` is the degree \(-1\) coefficient cohomology of the
stalk at `x` of `infiniteFourierChartVanishingCycles ℓ ψ K`. Let \(D\) be the projective
completion of the source line over \(k\), as in Laumon (1.4.1), printed p. 148. Let
\(S^{(sh)}_{\infty'}\) be the strict henselian trait of the target line at infinity, with
geometric special point \(\bar s_{\infty'}\). As in Laumon (2.3.3), printed p. 161, the
shifted extended Fourier kernel of `K` is pulled back to \(D\times_k S^{(sh)}_{\infty'}\),
and its vanishing cycles are taken relative to the second projection. They form a complex on
the special fibre
\((D\times_k S^{(sh)}_{\infty'})\times_{S^{(sh)}_{\infty'}}\bar s_{\infty'}\cong
D\times_k\bar s_{\infty'}\). The indexing points `x`
(`infiniteFourierSingularPoints k (gmOpen k)`) are geometric points of this special fibre over
\(\bar s_{\infty'}\) that lie outside \(\mathbf G_m\times_k\bar s_{\infty'}\). The proof of
(2.3.3.1) on printed p. 161 computes the geometric generic stalk of the Fourier transform at
\(\infty'\) by derived sections over this special fibre, and decomposes the result into the
terms at these points. For \(K = j_!F[1]\), the degree \(-1\) stalks at the points over zero
and over infinity are the underlying modules of the summands of (2.3.3.1)(iii). They are
stalks of vanishing cycles on the source side, not stalks of the Fourier transform.

`LocalFourierInfinityFactorsStatement` isolates the module identifications used from
Laumon's chart comparison (2.4.2.1), p. 162. For every nontrivial additive character `ψ`
it supplies a `LocalFourierSystem k` and two distinct singular points `x₀ ≠ xInfinity` over
the complement of \(\mathbf G_m\). For every lisse `F` on \(\mathbf G_m\) and
\(K = j_!F[1]\) (`zeroExtendedShift k ℓ F`), the stalk at `x₀` is isomorphic to
`localFourierZeroInfinity` of the restriction of `F` to the punctured end at zero, and the
stalk at `xInfinity` is isomorphic to `localFourierInfinityInfinity` of its restriction to
the punctured end at infinity. Degree \(-1\) on one side and degree \(1\) on the other
account for the shift by two in the chart comparison. The `LocalFourierSystem` is the
compatible system on chosen local vanishing cycles that `LocalFourierTameVanishingStatement`
takes as data. The private `localFourierStalkIsoOfLisseIso` uses it to transport an
isomorphism of lisse inputs to the degree-one local Fourier stalks.

## The proof

Fix `k`, `ℓ` and `ψ ≠ 1`, and a lisse `V` on the punctured end at infinity whose completed
slope support lies in `Set.Iic 1`.

1. `exists_lisse_upperStar_puncturedEndToGm` (from `CanonicalExtensionLisse`) gives a lisse `F` on
   \(\mathbf G_m\), tame at the origin, with an isomorphism from its restriction at infinity
   to `V`. The completed monodromy representations are isomorphic, so
   `slopeSummand_eq_bot_iff_of_iso` shows that the slope support of
   `infinityLisseMonodromy k ℓ F` lies in `Set.Iic 1`.
2. Put `K = zeroExtendedShift k ℓ F`; `isCurvePerverse_zeroExtendedShift` with the proved
   `zeroExtensionPerverse` makes it perverse.
   `genericRank_fourier_zeroExtendedShift_of_tame_zero` (from
   `FourierZeroExtensionRankAtMostOne`) computes the signed generic rank of the Fourier
   transform as \(-\operatorname{rank}F\). Only slopes in \((1,\infty)\) contribute
   correction terms to the generic rank formula, so the calculation includes slope one.
3. Stationary phase makes the target nearby cycles concentrated in degree \(-1\).
   `genericRank_eq_neg_infiniteFourierNearbyStalk_finrank` and
   `finite_finrank_infiniteFourierNearbyStalk` (from `FourierInfinityNearbyRank`) show that
   degree \(-1\) of the geometric nearby stalk `N` is finite of dimension
   \(\operatorname{rank}F\) over the coefficient field.
4. Stationary phase on the lisse open \(\mathbf G_m\) makes the derived nearby stalk `N`,
   with the restriction maps to the derived vanishing stalks at the singular points, a
   product (a limit fan) in the derived category. The tame rank formula, applied to the
   tame restriction at the origin, and the proved `lisseMonodromyRank` give the origin factor
   `infiniteFourierVanishingStalk ℓ ψ K x₀` the same dimension \(\operatorname{rank}F\).
5. Let `H` be the degree \(-1\) coefficient cohomology functor. It is additive
   (`ordinaryCoefficientCohomology_additive`, proved by composing the additive derived
   functors). `Functor.isZero_obj_of_finrank_eq_of_isLimitFan` (from `ProductFactorRank`)
   lifts the identity of each of the two distinct factors to a split inclusion into the
   derived product and applies `H` to these inclusions and the two projections. The images
   of both factors then embed jointly into `H N`. Since `H` of the origin factor already has
   the full dimension of `H N`, the factor at `xInfinity` vanishes.
6. The chart comparison at `xInfinity` and `localFourierStalkIsoOfLisseIso` applied to the
   isomorphism from step 1 carry this vanishing to `localFourierInfinityInfinity ℓ ψ V`.

The statement's two conjuncts are the two directions. They have the same end model and the
same kernel \(1/(tt')\), so the same argument proves both.
