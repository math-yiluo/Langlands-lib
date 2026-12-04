# Reduction of the rank and Swan conductor of \(\mathcal F^{(0,\infty')}\) to the global transform

`localFourierZeroInfinityRankSwanReduction` proves
`LocalFourierZeroInfinityRankSwanReductionStatement`: the two
propositions `LocalFourierZeroInfinityGlobalMonodromyStatement` and
`LocalFourierZeroInfinityGlobalRankSwanStatement` together imply
`LocalFourierZeroInfinityRankSwanStatement` (Laumon 1987,
Théorème (2.4.3)(i) b), printed p. 163). The two propositions are the
global facts used in Laumon's proof in (2.5.5), printed pp. 167–168. This
module states them and does not prove them.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## The global transform

Fix a finite field \(k\), a prime \(\ell\) different from its
characteristic and a nontrivial additive character \(\psi\) of \(k\)
with values in \(\overline{\mathbf Q}_\ell^\times\). Let \(F\) be a lisse
sheaf on \(\mathbb G_m = A - \{0\}\), with \(j : \mathbb G_m \to A\) the
inclusion.

- `zeroExtensionTransform k ℓ ψ F` is
  \(M = \mathrm{FT}_\psi(j_!F[1])[-1]\), the complex that
  `FourierZeroExtensionRanksStatement` calls `M`. The functor
  `boundedConstructibleArithmeticFourier` is Laumon's
  \(\mathcal F_\psi\) of (1.2.1.1), which commutes with shifts, so
  \(M\) is Laumon's \(\mathcal F_\psi(j_!F)\).

The module also uses two declarations of `InfinityMonodromyBaseChange`:

- `infinityEndLisseSheaf k ℓ K n` is the pullback
  `infinityEndSheaf k ℓ K n` of \(\mathcal H^nK\) to the punctured
  henselian trait at \(\infty\), bundled as a lisse sheaf with the proof
  `infinityEndLisse` of `InfinityEndLisseStatement`.
- `infinityMonodromy_eq_of_isAdicLisseSheaf` says that, when
  \((\mathcal H^nK)|_{\eta_\infty}\) is lisse,
  `infinityMonodromy k ℓ K n` is the field monodromy of that lisse sheaf
  restricted along `completionRestriction k`. This is the first branch of
  the definition of `infinityMonodromy`.

The transform lives on the same line `fourierLine k`, so its end
\(\infty'\) is the end `.infinity` of that line. All punctured end traits
are the same scheme `Spec (endField k)`. Laumon's identification
\(\pi' : \eta' \to \eta_{\infty'}\), \(\pi' \mapsto 1/x' = y'\), is
therefore the identity here.

## The two premises

Both premises take \(\psi \ne 1\), a lisse sheaf \(F\) on
\(\mathbb G_m\) tame at \(\infty\) (`IsTameLisseAt k ℓ .infinity F`), a
lisse sheaf \(V\) on the punctured trait at the origin and an
isomorphism \(F|_{\eta_0} \cong V\)
(`F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V`). As in
`LocalFourierZeroInfinityRankSwanStatement`, \(r\) is the rank of the
field monodromy \(A\) of \(V\). \(s\) is the `ladicSwan` of the
restriction of \(A\) along `completionRestriction k`.

**Global monodromy.** `LocalFourierZeroInfinityGlobalMonodromyStatement`
says that for every compatible system `S : LocalFourierSystem k` there is
a linear isomorphism \(\theta\) from the field monodromy \(W\) of
\((\mathcal H^0M)|_{\eta_{\infty'}}\) onto the stalk
`localFourierZeroInfinity ℓ ψ V` (viewed as a
\(\overline{\mathbf Q}_\ell\)-vector space by `localFourierStalkScalars`).
Moreover, \(\theta\) intertwines \(W\) with every action map of
`localFourierZeroInfinityAction ℓ ψ S V`
(`IsLocalFourierStalkIdentification`). This is Laumon's isomorphism
\(\pi'^*(\mathcal F_\psi(j_!F)|_{\eta_{\infty'}}) \cong
\mathcal F^{(0,\infty')}_\psi(V)\), printed p. 168, obtained from
stationary phase (2.3.3.1)(iii), p. 161, the comparison of global and
local vanishing cycles in Lemme (2.4.2.1)(i) and (iii), p. 162, and
(2.5.3), pp. 165–167. The text of (2.5.5) cites (2.4.2.1)(ii) and (iii).
The origin summand of (2.3.3.1)(iii) is compared with the local transform
by clause (i), whose uniformizers are \(\pi \mapsto x\) and
\(\pi' \mapsto 1/x'\). Clause (ii) has \(\pi' \mapsto x'\) and
belongs to the dual origin. Clause (iii) treats the summand at
\(\infty\), which vanishes for tame \(F\) by (2.5.3). The premise quantifies over every system, like the target.
The Markdown page of `LocalFourierRankSwan` explains why the action maps
do not depend on the system.

**Global rank and Swan conductor.**
`LocalFourierZeroInfinityGlobalRankSwanStatement` says that the local
monodromy \(N\) = `infinityMonodromy k ℓ M 0` of \(\mathcal H^0M\) at
\(\infty'\) has rank \(r+s\) and Swan conductor \(s\). In Laumon's proof,
printed p. 168, these come from the following facts:

- Corollaire (2.3.1.3)(i), p. 159: since \(F\) is tame at \(\infty\),
  \(M|_{A'-\{0'\}}\) is lisse of rank \(r(F) + s_0(F) = r + s\), placed
  in degree \(0\). The signed stalk rank \(r_{0'}(M)\), the alternating
  sum of the ranks of the stalks of the cohomology sheaves of \(M\) at
  \(0'\), is \(s\). To see this, write \(K = j_!F[1]\) and
  \(K' = \mathrm{FT}_\psi(K)\), so that \(M = K'[-1]\). Signed ranks
  ((2.2.1), p. 155) change sign under a shift by one, so the generic
  signed rank of \(K'\) is \(r(K') = -(r+s)\). Proposition
  (2.3.1.1)(iii), p. 158, gives the signed stalk rank of \(K'\) at
  \(0'\):
  \(r_{0'}(K') = r(K') + r(F_{\eta_\infty}) - s(F_{\eta_\infty})\), where
  \(F_{\eta_\infty}\) is the local monodromy of \(F = \mathcal H^{-1}K\)
  at \(\infty\), all of whose slopes lie in \([0,1[\). As \(F\) is tame
  at \(\infty\), \(r(F_{\eta_\infty}) = r\) and
  \(s(F_{\eta_\infty}) = 0\), so
  \(r_{0'}(K') = -(r+s) + r - 0 = -s\), and the shift gives
  \(r_{0'}(M) = s\). Corollaire (2.3.1.3)(i) prints \(r(K)\) in place of
  \(r(K')\). In the Library both facts form a clause of
  `FourierZeroExtensionRanksStatement`, whose docstring records this
  correction; its Markdown page carries out the same calculation.
- \(M|_{\eta_{0'}}\) is tame, by (2.3.2.1), p. 160, (2.4.2.1) and (2.5.3).
- \(R\Gamma_c(A'_{\bar k}, M) = 0\), by Fourier involutivity and proper
  base change.

The Grothendieck–Ogg–Shafarevich formula on \(A'\) then gives
\(0 = \chi_c(A'_{\bar k}, M) = (r+s)\,\chi_c(\mathbb G_{m,\bar k})
- \mathrm{Sw}_{0'}(M) - \mathrm{Sw}_{\infty'}(M) + s\). Here
\(\chi_c(\mathbb G_{m,\bar k}) = 0\) and \(\mathrm{Sw}_{0'}(M) = 0\), so
the Swan conductor at \(\infty'\) is \(s\).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## The proof

Given `S` and `V`, `exists_lisse_upperStar_puncturedEndToGm` (end
`.zero`) gives a lisse \(F\) on \(\mathbb G_m\) with
\(F|_{\eta_0} \cong V\), tame at the opposite end
`FourierEnd.zero.opposite`, which is `.infinity` by definition. This is
the canonical extension of (2.2.2.2) used in (2.5.5). The global
monodromy premise gives \(\theta\) and the stalk identification for the
field monodromy \(W\) of `infinityEndLisseSheaf k ℓ M 0`. The first
clause of `ladicFieldMonodromyStatement` makes \(W\) continuous and
defined over a finite extension of \(\mathbf Q_\ell\). The global rank
and Swan premise gives the rank and Swan conductor of \(N\).
`infinityMonodromy_eq_of_isAdicLisseSheaf`, applied to the proof
`infinityEndLisse`, rewrites \(N\) as the restriction of \(W\) along
`completionRestriction k`. A restriction has the same rank by
definition. \(W\) and \(\theta\) are therefore the witnesses required by
`LocalFourierZeroInfinityRankSwanStatement`.
