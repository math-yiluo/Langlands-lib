# Reduction of the global monodromy comparison for \(\mathcal F^{(0,\infty')}\) to stationary phase

`localFourierZeroInfinityGlobalMonodromyReduction` proves
`LocalFourierZeroInfinityGlobalMonodromyReductionStatement`. The
proposition says that five statements together imply
`LocalFourierZeroInfinityGlobalMonodromyStatement` of
`LocalFourierRankSwanReduction`:

- `FourierInfinityStationaryPhaseStatement`, the stationary phase at
  infinity (Laumon 1987, (2.3.3.1)(iii), printed p. 161);
- `InfiniteFourierTargetMonodromyStatement`, the generic monodromy at
  \(\infty'\) as a nearby stalk;
- `InfiniteFourierGmSingularPointsStatement`: the image of
  \((0,\infty')\) is a singular point of \(\mathbb G_m\), and every
  singular point is the image of \((0,\infty')\) or of
  \((\infty,\infty')\);
- `LocalFourierZeroInfinityGlobalStalkStatement`, the stalk at
  \((0,\infty')\) as \(\mathcal F^{(0,\infty')}_\psi(V)\) (Lemme
  (2.4.2.1)(i), p. 162);
- `LocalFourierInfinityInfinityGlobalVanishingStatement`, the vanishing
  of the stalk at \((\infty,\infty')\) for \(F\) tame at \(\infty\)
  (Lemme (2.4.2.1)(iii) and (2.5.3), p. 165).

The last four are stated in `LocalFourierGlobalMonodromyInputs`, whose
Markdown page describes them. None of the five is proved in this
module.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## The conclusion

`LocalFourierZeroInfinityGlobalMonodromyStatement` takes
\(\psi \ne 1\), a system `S : LocalFourierSystem k`, a lisse sheaf \(F\)
on \(\mathbb G_m\) tame at \(\infty\) and a lisse sheaf \(V\) on the
punctured trait at the origin with \(F|_{\eta_0} \cong V\). Let \(W\) be
the field monodromy of \((\mathcal H^0M)|_{\eta_{\infty'}}\) for
\(M = \mathrm{FT}_\psi(j_!F[1])[-1]\) (`zeroExtensionTransform k ℓ ψ F`).
The statement gives a linear isomorphism from \(W\) onto
`localFourierZeroInfinity ℓ ψ V` that intertwines \(W\) with
`localFourierZeroInfinityAction ℓ ψ S V`. This is Laumon's isomorphism
\(\pi'^*(\mathcal F_\psi(j_!F)|_{\eta_{\infty'}}) \cong
\mathcal F^{(0,\infty')}_\psi(V)\) in (2.5.5), printed p. 168.

## The proof

Write \(K = j_!F[1]\) (`zeroExtendedShift k ℓ F`).

1. **Restriction.** `exists_stationaryPhase_isIso_zeroInfinity`: the
   stationary phase for \(\psi \ne 1\) gives a system `S₀` on the chart
   at \(\infty'\) satisfying `VanishingCyclesMaps.IsSystem`, with
   `IsInfiniteFourierStationaryPhase ℓ ψ S₀ K`. Its second clause,
   applied to the open \(\mathbb G_m\), on which the cohomology sheaves of
   \(K\) are lisse (`isAdicLisseSheaf_zeroExtendedShift`), gives a
   limit fan. Its factors are the stalks at the singular points of
   \(\mathbb G_m\). The vanishing statement at \((\infty,\infty')\) and
   `isIso_homology_infiniteFourierStalkRestriction_zeroInfinity` show
   that degree \(-1\) of the restriction to the stalk at \((0,\infty')\)
   is an isomorphism \(R\) (`zeroInfinityStalkRestrictionIso`).
   `isZero_infiniteFourierChartStalk_infinityInfinity` identifies the
   stalk at \((\infty,\infty')\) on the global chart with the one on the
   chart of the stationary phase, which is the same complex.
2. **Stalk at \((0,\infty')\).** The stalk statement gives a system
   `S₁` on the global chart, a system `T : LocalFourierSystem k` and an
   isomorphism \(d\) from degree \(-1\) of that stalk onto
   \(\mathcal F^{(0,\infty')}_\psi(V)\), intertwining the action of `S₁`
   with that of `T`.
3. **Equivariance.** `S₀` and `S₁` are equivariant, and the stationary
   phase makes `mor₂` of the chart kernel an isomorphism. By
   `localFourierGlobalStalkAction_zeroInfinity_eq` they give the same
   action at \((0,\infty')\). `zeroInfinityStalkRestrictionIso_comm`,
   from `homology_restriction_zeroInfinity_comm`, then shows that \(R\)
   intertwines the nearby-cycles action with the action of `S₁`.
4. **Monodromy.** The nearby-stalk statement in degree \(-1\) gives an
   identification \(\theta_1\) of the field monodromy of
   \((\mathcal H^{-1}\mathrm{FT}_\psi K)|_{\eta_{\infty'}}\) with the nearby
   stalk. `zeroExtensionTransformShiftEquiv` (from
   `fieldMonodromyShiftEquiv`) makes \(W\) equivalent to that field
   monodromy.
5. **Assembly.**
   `exists_localFourierZeroInfinityIdentification_of_restriction` composes
   the equivalence, \(\theta_1\), \(R\) and \(d\) using
   `IsLocalFourierStalkIdentification.trans_equiv` and
   `IsLocalFourierStalkIdentification.trans_iso`. The resulting square
   commutes for the action of the given `S` by `comp_comp_eq_of_comm`.
   The last equality used there is `isLocalFourierStalkCanonical` of
   `LocalFourierStalkCanonicity`: the local actions of `T` and `S` on
   \(\mathcal F^{(0,\infty')}_\psi(V)\) agree.

`exists_localFourierZeroInfinityGlobalMonodromy` carries out these steps
for one \(F\) and \(V\), and the main theorem applies it.

## Implementation notes

The global chart and the chart of the stationary phase are the same
scheme by definition, and the global vanishing cycles are
`infiniteFourierChartVanishingCycles`. Elaborating goals that mix the
two forms is expensive. The bridge declarations above therefore have
explicit types, and the proofs bind terms with `have` before
destructuring them. Destructuring a term directly with `obtain` would
check the whole goal again.
