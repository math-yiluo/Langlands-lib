# The rank and Swan conductor of \(\mathcal F_\psi(j_!F)\) at \(\infty'\) from the conductor formulas

`localFourierZeroInfinityGlobalRankSwanReduction` proves
`LocalFourierZeroInfinityGlobalRankSwanReductionStatement`: the two
propositions

- `FourierZeroExtensionRanksStatement` (Laumon 1987, Corollaire
  (2.3.1.3)(i), printed p. 159, for \(K = j_!F[1]\)) and
- `FourierLocalRankStatement` (Laumon 1987, Proposition (2.3.1.1),
  printed pp. 158–159)

together imply `LocalFourierZeroInfinityGlobalRankSwanStatement` of the
module `LocalFourierRankSwanReduction`. That proposition is the numerical
half of Laumon's proof of Théorème (2.4.3)(i) b) in (2.5.5), printed
p. 168. Let \(F\) be a lisse sheaf on \(\mathbb G_m\), tame at \(\infty\),
whose restriction to the punctured henselian trait at the origin is
isomorphic to \(V\). Let \(M = \mathrm{FT}_\psi(j_!F[1])[-1]\). Let
\(r\) be the rank of the field monodromy of \(V\) and \(s\) the Swan
conductor of its restriction along `completionRestriction k`. Then the
local monodromy \(N\) of \(\mathcal H^0M\) at \(\infty'\) has rank
\(r + s\) and Swan conductor \(s\). This module does not prove the two
hypotheses.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The proof also uses the theorem `originLisseSwan` of the module
`OriginLisseSwan`. It says that the Swan conductor `lissePointSwan` of a
lisse sheaf \(F\) on \(\mathbb G_m\) at the origin, computed at a place
of \(k(x)^{\mathrm{sep}}\) above \(0\) through a completion datum, is the
Swan conductor of the field monodromy of
`F.upperStar ℓ (puncturedEndToGm k .zero)` restricted along
`completionRestriction k`. Both numbers are Laumon's \(s_0(F)\), the Swan
conductor of the \(G_0\)-module \(F_{\bar\eta_0}\) ((2.1.1), p. 151,
(2.1.2.5), p. 152, and (2.2.1), p. 155).

## The lemmas

Throughout, \(K\) is a bounded constructible complex on the line
`fourierLine k`.

- `nonempty_infinityMonodromy_shift_neg_one_iso`: if \(-1 + n = m\),
  then the local monodromy at \(\infty\) of \(\mathcal H^n(K[-1])\) is
  isomorphic to that of \(\mathcal H^mK\). Both are field monodromies of
  lisse sheaves (`infinityMonodromy_eq_of_isAdicLisseSheaf` with
  `infinityEndLisse`). The isomorphism comes from
  `curveCohomologySheafShiftIso`, pulled back to the punctured trait.
- `finrank_infinityMonodromy_eq_zero_of_shift`: suppose the cohomology
  sheaves of \(K[-1]\) vanish on \(\mathbb G_m\) outside degree \(0\).
  Then the local monodromy of \(\mathcal H^nK\) at \(\infty\) is zero
  for \(n \ne -1\). By `infinityMonodromyRank` its dimension is that of
  the generic stalk of \(\mathcal H^nK\). That stalk vanishes because
  \(\mathcal H^nK\) vanishes on \(\mathbb G_m\)
  (`isZero_genericStalk_of_isZero_restrict`).
- `isAdicLisseSheaf_of_shift_neg_one`: if the cohomology sheaves of
  \(K[-1]\) are lisse on \(\mathbb G_m\), so are those of \(K\).
- `conductorSum_eq_totalConductor_origin`: suppose the Weil realization
  of \(K\) is perverse and its cohomology sheaves are lisse on
  \(\mathbb G_m\). Then \(\sum_x \deg(x)\,a_x(K) = a_0(K)\), the sum
  running over the closed points of the line. Away from the origin
  \(K\) is lisse, so \(a_x(K) = 0\) by Lemme (2.2.1.1), p. 155
  (`curvePerverseLissity`). The origin has degree \(1\)
  (`fourierLineFinitePoints`).
- `genericRank_zeroExtendedShift` and
  `stalkRank_zeroExtendedShift_origin`: \(r(j_!F[1]) = -r(F)\) and
  \(r_0(j_!F[1]) = 0\). These follow from `zeroExtensionLocalTerms` and
  the sign \((-1)^1\) of the shift (`genericRank_shift`,
  `stalkRank_shift`).
- `rank_swan_of_slope_conductors`, the slope computation. Let \(K'\) be
  a complex of which only degree \(-1\) contributes at \(\infty\), with
  local monodromy \(N' = (\mathcal H^{-1}K')_{\bar\eta_\infty}\). Let
  \(d_\mu\) be the dimension of its slope-\(\mu\) part. Let
  \(r, s_0, a\) be real numbers with
  \[ r(K') = -(r+s_0),\quad a \le -r,\quad
     -r = a - r_{]1,\infty[}(K') + s_{]1,\infty[}(K'),\quad
     0 = -r - r_{[0,1[}(K') + s_{[0,1[}(K'). \]
  Then \(N'\) has rank \(r + s_0\) and Swan conductor \(s_0\). The
  signed invariants are \(r_I(K') = -\sum_{\mu\in I} d_\mu\) and
  \(s_I(K') = -\sum_{\mu\in I}\mu\,d_\mu\)
  (`infinitySlopeRank_eq_neg_slopeDim`,
  `infinitySlopeSwan_eq_neg_slopeDim`). The slopes are \(\ge 0\), so
  \([0,1[\) may be replaced by \(]-\infty,1[\). The third relation reads
  \(\sum_{\mu>1}(\mu-1)\,d_\mu = a + r \le 0\). The sum is \(\ge 0\), so
  it vanishes. The rank of \(N'\) is \(\sum_\mu d_\mu = r + s_0\)
  (`genericRank_eq_neg_slopeDim`). Its Swan conductor is
  \(\sum_\mu \mu\,d_\mu\) (`ladicSwan_eq_Iio_add_one_add_Ioi`). With the
  fourth relation and the vanishing sum, this is
  \((\sum_{\mu<1} d_\mu - r) + d_1 + \sum_{\mu>1} d_\mu = s_0\).

## The proof

Fix \(\psi \ne 1\), \(F\) tame at \(\infty\) and an isomorphism
\(F|_{\eta_0} \cong V\). Write \(K = j_!F[1]\), \(K' = \mathrm{FT}_\psi(K)\)
and \(M = K'[-1]\). Let \(r(F)\) be the rank of \(F\) and \(s_0(F)\) its
Swan conductor at the origin (`lissePointSwan`).

1. The tame clause of `FourierZeroExtensionRanksStatement` (Corollaire
   (2.3.1.3)(i) with Proposition (2.3.1.1)(iii)) says three things. The
   cohomology sheaves of \(M\) are lisse on \(\mathbb G_m\) and vanish
   there outside degree \(0\). Moreover \(r(M) = r(F) + s_0(F)\) and the
   signed stalk rank of \(M\) at \(0'\) is \(s_0(F)\). Hence
   \(r(K') = -(r(F)+s_0(F))\) and \(r_{0'}(K') = -s_0(F)\)
   (`genericRank_shift_neg_one`, `stalkRank_shift_neg_one`). Only degree
   \(-1\) of \(K'\) contributes at \(\infty'\)
   (`finrank_infinityMonodromy_eq_zero_of_shift`).
2. \(K\) and \(K'\) have perverse Weil realizations
   (`isCurvePerverse_zeroExtendedShift`,
   `isCurvePerverse_fourier_zeroExtendedShift` with
   `zeroExtensionPerverse`). Lemme (2.2.1.1) at \(0'\)
   (`curvePerverseLissity`) gives
   \(a_{0'}(K') \le r(K') - r_{0'}(K') = -r(F)\). By
   `conductorSum_eq_totalConductor_origin`,
   \(\sum_{x'}\deg(x')\,a_{x'}(K') = a_{0'}(K')\).
3. Formulas (i)' and (iii)' of `FourierLocalRankStatement` for \(K\),
   with \(r(K) = -r(F)\) and \(r_0(K) = 0\), read
   \(-r(F) = a_{0'}(K') - r_{]1,\infty[}(K') + s_{]1,\infty[}(K')\) and
   \(0 = -r(F) - r_{[0,1[}(K') + s_{[0,1[}(K')\).
4. `rank_swan_of_slope_conductors`, with \(r = r(F)\), \(s_0 = s_0(F)\)
   and \(a = a_{0'}(K')\), shows that
   \((\mathcal H^{-1}K')_{\bar\eta_{\infty'}}\) has rank
   \(r(F)+s_0(F)\) and Swan conductor \(s_0(F)\). By
   `nonempty_infinityMonodromy_shift_neg_one_iso`, the same holds for
   \(N\), the local monodromy of \(\mathcal H^0M\).
5. `lisseMonodromyRank` and the isomorphism \(F|_{\eta_0} \cong V\) give
   \(r = r(F)\). `originLisseSwan` and the same isomorphism
   (`ladicSwan_congr`) give \(s = s_0(F)\).

## Comparison with Laumon's argument

On p. 168 Laumon obtains the Swan conductor of \(M\) at \(\infty'\) from
three facts. First, \(R\Gamma_c(A'_{\bar k}, M) = 0\), by involutivity of
the Fourier–Deligne transform and proper base change. Second, \(M\) is
tame at \(0'\). Third, the Grothendieck–Ogg–Shafarevich formula on
\(A'\). The proof above uses instead the inverse formulas (i)' and (iii)'
of (2.3.1.1). Laumon deduces these, on p. 159, from (i) and (iii) by the
same involutivity, and (i) and (iii) come from the
Grothendieck–Ogg–Shafarevich formula. The proof also uses the inequality
of Lemme (2.2.1.1). It needs neither the tameness of \(M\) at \(0'\) nor
the vanishing of \(R\Gamma_c\). The inequality forces the slopes of \(N\)
to be \(\le 1\) and fixes \(a_{0'}(K') = -r(F)\).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
