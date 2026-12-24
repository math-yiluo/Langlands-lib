# Stable germ data at a class from the weighted germ expansions

Sources:

- J. Arthur, *A stable trace formula III. Proof of the main theorems*, §3:
  Proposition 3.1(a), (b) and (b′), pp. 29–30, with the proof of
  cuspidality by descent in (a), p. 34; the stable germ expansion
  (3.5)–(3.6) and the argument leading to (3.7), pp. 34–36; and (3.9),
  pp. 38–39 (`arthur-stable-trace-formula-III`, SHA-256
  `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1 (2016), II.2.4–II.2.6, pp. 263–268
  (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

This module is the stable counterpart of
`Langlands.Stabilization.Geometric.LocalGermExpansion`. Let \(G_v\) be
quasi-split, \(M\) a Levi subgroup, \(M'\) an elliptic endoscopic datum of
\(M\), and \(f_v\) a cuspidal test, unstable if \(M'=M\). For strongly \(G\)-regular \(\gamma'_v\)
near a semisimple stable class \(d'_v\) of \(\widetilde M'_v\), Arthur
writes the stable weighted integral \(S^G_M(M'_v,\gamma'_v,f_v)\) as the sum
of

- the top term (3.5),
  \(\sum_{\gamma_v} h^G_M(M'_v,\gamma'_v,\gamma_v)\,f^{\mathcal E}_{v,G}(\gamma_v)\),
  with \(\gamma_v\) running over the singular classes of \(G_v\) over
  \(d_v\), and
- the terms (3.6), a sum over the Levi subgroups \(L\ne G\) containing
  \(M\) and the endoscopic data \(L'\in\mathcal E_{M'}(L)\) of
  \(\iota_{M'}(L,L')\) times
  \(\sum_{\delta'_v} h^{\widetilde L'}_{\widetilde M'}(\gamma'_v,\delta'_v)\,
  S^G_L(L'_v,\delta'_v,f_v)\).

The term of \(L=M\), \(L'=M'\) is the right-hand side of (3.7). Arthur
shows that the other terms vanish at \(f_v\). In (3.5) this
uses the descent formula, or for a central class the elliptic germs and
the parabolic orbital integrals. In (3.6) it uses the induction hypothesis
(1.3) if \(L'\ne L\), and if \(L'=L\) (so that \(M'=M\)) the stability of
\(S^G_L(\delta_v,\cdot)\) together with the instability of \(f_v\). This
module packages the distribution-valued expansion of
Mœglin–Waldspurger, with the terms of (3.6) listed by pairs
\((L,L')\), and these comparisons into the structure
`StableWeightedGermData`. From these data it proves (3.7) in a form that
does not depend on bases.

## The data

`stableLeviTerms B weight T J h` is the linear map
\(\tau\mapsto\sum_{L}\sum_{L'}\mathrm{weight}(L,L')\,J_{L,L'}(h_{L,L'}(\tau))\).
`stableLeviTerms_apply` evaluates it at a test.

`StableWeightedGermData hg φ`, for a stable germ representative `g₀`
(`hg : IsGerm A F g₀`) of the stable tests `A` of \(M'\) along the filter
`F` of regular indices near the class, consists of the following.

- The tests `B` of \(G_v\), the test `test` (\(f_v\)), the semisimple
  parameters `p : B.Index → Y` and the finite set `C` of classes over the
  given class. The filter `near` on distributions of `A`, with
  `tendsto : Tendsto A.eval F near`.
- The stable weighted integral `S` (\(S^G_M(M',\cdot)\)) and
  `regular : φ =ᶠ[F] fun x => S (A.eval x) test`.
- The stable rows `s` of `B` in the sense of
  `Langlands.Stabilization.Local.Weighted.StableGerm`.
- A finite type `Λ` of the Levi subgroups \(L\ne G\) that contain \(M\)
  properly, for each `L` a finite type `E L` of the endoscopic data
  \(L'\in\mathcal E_{M'}(L)\), the coefficients `weight L L'`
  (\(\iota_{M'}(L,L')\)), the stable tests `T L L'` of
  \(\widetilde L'\), the stable weighted integrals `J L L'`
  (\(S^G_L(L',\cdot)\)) and the stable germs `h L L'` from \(M'\) to
  \(L'\). The predicate `IsLevi L L'` marks the datum \(L'=L\), which
  exists only if \(M'=M\). The field `unstable` asserts that if some
  `IsLevi L L'` holds, then `test ∈ stableKernel B s`: all stable regular
  orbital integrals of the test vanish. Arthur assumes \(f_v\) unstable
  in the case \(M'=M\) (Proposition 3.1(b′)), and not in the case
  \(M'\ne M\) (Proposition 3.1(b)).
- The top germ `topGerm` and
  `expansion : WeightedExpansion A B near p C S (S.comp g₀ + stableLeviTerms B weight T J h) topGerm`:
  the range of `topGerm` lies in the distributions supported on `C`, and
  for every test, near the class,
  \(S(\gamma)(f)=\mathrm{topGerm}(\gamma)(f)+S(g_0(\gamma))(f)
  +\sum_{L,L'}\mathrm{weight}(L,L')\,J_{L,L'}(h_{L,L'}(\gamma))(f)\).
- The comparisons of pp. 35–36, all at the test and near the class:
  `endoscopic_vanish` (for \(L'\ne L\), the term
  \(J_{L,L'}(h_{L,L'}(\gamma))\) vanishes at the test; this is (1.3)),
  `levi_stable` (for \(L'=L\), the distribution
  \(J_{L,L}(h_{L,L}(\gamma))\) lies in `stableDual B s`, the annihilator of
  the stable kernel) and `top_vanish` (the top term vanishes at the test).

## Results

- `apply_eq_zero_of_mem_stableDual`: a distribution in `stableDual B s`
  vanishes at a test in `stableKernel B s`.
- `StableWeightedGermData.lower_vanish`: near the class, every term
  \(J_{L,L'}(h_{L,L'}(\gamma))\) vanishes at the test: by
  `endoscopic_vanish` if \(L'\ne L\), and by `levi_stable`, `unstable` and
  `apply_eq_zero_of_mem_stableDual` if \(L'=L\).
- `StableWeightedGermData.singular` is the linear form
  \(\tau\mapsto S(\tau)(\mathrm{test})\) on the stable local dual
  `geometricAt A F`, and `singular_apply` evaluates it.
- `StableWeightedGermData.eventuallyEq` is (3.7):
  `φ =ᶠ[F] fun x => d.singular (germAt hg x)`. Near the class, the stable
  regular value is the stable weighted integral at the stable Shalika
  germ of the regular element. The proof evaluates the expansion at the
  test and removes the top term by `top_vanish` and the terms of
  `stableLeviTerms` by `lower_vanish`.
- `top_vanish_of_basis`: for a basis `bt` of the distributions supported
  on the classes, the top term vanishes near the class if for every basis
  vector either the coordinate of the top germ vanishes near the class or
  the test vanishes at the vector. `top_vanish_of_stableBasis` adds the
  case of a basis vector in `stableDual B s`, where the unstable test
  vanishes. This is Arthur's case analysis of (3.5). The coordinates
  vanish by the descent formula at a noncentral class and by the elliptic
  germs at a central class, except at the stable vectors. At the
  parabolic unipotent vectors the cuspidal test vanishes.
- `centralEpsilon_of_stableWeightedGerms` is Proposition 3.1(b), (b′) and
  (3.9) at a place with a central character, for the orbital chart of the
  stable orbital integrals. With stable weighted germ data at every class,
  it applies `centralEpsilon_construction` of
  `Langlands.Stabilization.Geometric.LocalCentralCancellation` to the
  singular forms and their (3.7). It gives a unique `ε` with the
  prescribed regular values whose sum with `κ` comes from the compactly
  supported tests. At every class, the central component of `ε f` takes
  on the stable local dual the values \(\tau\mapsto S(\tau)(\mathrm{test})\).
- `weighted_of_stableWeightedGerms` is Proposition 3.1(b) and (b′) at a
  place in the form of a local representative on the Levi subgroup. Its
  hypotheses are those of `weighted_of_stableGerms` in
  `Langlands.Stabilization.Geometric.LocalWeightedLifts`, except that
  `StableWeightedGermData` replaces `StableGermData`. The values `a f γ`
  are \(S(\mathrm{dual}\,\gamma)(\mathrm{test})\) for the data at the class
  `pt γ`, and with the descent formula at the induced arguments every test
  has a representative, cuspidal under `Cf f`. The proof combines
  `centralEpsilon_of_stableWeightedGerms` with
  `LeviRealization.exists_lift` and `descent_sum_eq_zero`.
- `weighted_of_weightedGerms` is the ordinary counterpart, Proposition
  3.1(a) at a place. Its hypotheses are those of `weighted_of_ordinaryGerms`
  in `LocalWeightedLifts`, except that the distribution-valued
  `WeightedGermData` of `Langlands.Stabilization.Geometric.LocalGermExpansion`
  replaces `OrdinaryGermData`, so that
  `Ordinary.Local.OrdinaryGermCancellationStatement` is not used. The values
  `a f γ` are `IE (dual γ) test - I (dual γ) test` for the data at the class
  `pt γ`, the difference of (3.1). With the descent formula at the induced
  arguments, with vanishing coefficient of the top Levi subgroup and the
  induction hypothesis (1.2) for the others, every test has a
  representative, cuspidal under `Cf f`. The proof combines
  `centralEpsilon_of_weightedGerms` with `LeviRealization.exists_lift` and
  `descent_sum_eq_zero`.

## Laws used and conventions

- No law of Mœglin–Waldspurger is used in a proof. The expansion is the
  field `expansion`, a `WeightedExpansion`. This is the shape in which the
  third conjunct of `WeightedTransferLaws` in
  `Langlands.Stabilization.Local.Weighted.WeightedTransferStatement`
  states the expansion of `stableWeighted E I S`, obtained there from the
  expansions of the ordinary and endoscopic integrals. The module does not
  derive the field from that law. It does not use `GermComparisonLaws` or
  the scalar `Ordinary.Local.StableGermCancellationStatement`.
  Every comparison is one of the fields `unstable`, `endoscopic_vanish`,
  `levi_stable` and `top_vanish`.
- Mœglin–Waldspurger work with a twisted space and a character. As in
  `LocalGermExpansion`, the statements are about linear maps between duals
  of abstract test spaces `Tests`, and Arthur's case with the central
  character built into the test spaces is an instance of them.
- Measures. The test spaces carry fixed Haar measures and distributions
  are in the dual coordinates. Arthur's inner sums over bases
  \(\delta'_v\) are the values of the weighted integrals at the
  distribution-valued germs, so the data do not depend on bases.
  `singular` is defined without a basis.

## Scope

The module does not prove the following inputs.

- The expansion `expansion` itself, which rests on the expansions and
  transfer of Mœglin–Waldspurger II.2.4–II.2.6.
- The comparisons `endoscopic_vanish` and `levi_stable`, which Arthur
  derives from the induction hypothesis (1.3), and `top_vanish` or the
  inputs of `top_vanish_of_stableBasis`.
- The hypotheses of `centralEpsilon_construction` listed in
  `LocalCentralCancellation`, and the descent formula at the induced
  arguments in `weighted_of_stableWeightedGerms`.
