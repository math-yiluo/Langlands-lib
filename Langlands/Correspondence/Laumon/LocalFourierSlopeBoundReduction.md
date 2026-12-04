# Reduction of the slope bound for `F^(0,∞')`

Module `Langlands.Correspondence.Laumon.LocalFourierSlopeBoundReduction`.
`localFourierSlopeLessThanOneReduction` proves `LocalFourierSlopeLessThanOneReductionStatement`:

`LocalFourierLeftCompositionStatement → LocalFourierExchangedCompositionStatement →`
`LocalFourierZeroInfinityRankSwanStatement → LocalFourierReflectionTateInvarianceStatement →`
`LocalFourierSlopeLessThanOneStatement`,

in the universe `u` of the finite field. The conclusion is Laumon's Théorème (2.4.3)(i) b), p. 163:
every slope of \(\mathcal F^{(0,\infty')}(V)\) is \(<1\). The premises are the two composition
isomorphisms of (2.5.6), p. 169 (module `LocalFourierInverse`), the rank and Swan conductor of
\(\mathcal F^{(0,\infty')}(V)\) of (2.5.5), pp. 167–169 (module `LocalFourierRankSwan`), and the
invariance of the rank and slopes under \(W \mapsto a^*W(1)\), with its full faithfulness (module
`LocalFourierReflectionTateInvariance`).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Supporting lemmas

- `le_of_slope_sums` and `eq_zero_of_slope_sums_eq`: the numerical step on a finitely supported
  family of dimensions \(d_\mu\). If \(\sum_\mu d_\mu = r + s\), \(\sum_\mu \mu d_\mu = s\),
  \(\sum_{\mu<1} d_\mu = r' + s'\) and \(\sum_{\mu<1}\mu d_\mu = s'\), then \(r \le r'\), since
  \(\mu d_\mu \ge d_\mu\) for \(\mu \ge 1\). If \(\sum_{\mu<1} d_\mu = \sum_\mu d_\mu\), then
  \(d_\mu = 0\) for \(\mu \ge 1\).
- `reflectionTate_invariants`: the rank and slope dimensions of \(a^*X(1)\) are those of `X`.
- `rank_swan_of_zeroInfinityLift`: for a lisse lift `F` of \(\mathcal F^{(0,\infty')}\) on all
  inputs, the monodromy of `F V` has rank \(r(V) + s(V)\) and Swan conductor \(s(V)\). The
  representation given by `LocalFourierZeroInfinityRankSwanStatement` and the monodromy of `F V`
  are identified with the same stalk compatibly with the action, hence equivalent
  (`IsLocalFourierStalkIdentification.equiv`).

## The argument

`endLisseSlopesLessThanOne_of_compositions` proves that the value `W = F₁ V` of the lift `F₁` of
the left composition has all slopes `< 1`. Write `G₁` for the lift of the exchanged transform in
the left composition, `F₂` and `G₂` for the lifts of the exchanged composition, \(r = r(V)\),
\(s = s(V)\), and \(d_\mu\) for the slope dimensions of `W` (`endSlopeDim`, module
`EndLisseSlopes`).

1. By (2.5.5), `W` has rank \(r+s\) and Swan conductor \(s\), so \(\sum d_\mu = r+s\) and
   \(\sum \mu d_\mu = s\).
2. The left composition gives \(a^*G_1(W)(1) \cong V\), so `X = G₁ W` has rank `r` and Swan
   conductor `s`.
3. `exists_endLisseSlopeRetract` gives a retract `W'` of `W` (`i : W' ⟶ W`, `p : W ⟶ W'`,
   `i ≫ p = 𝟙`) with slope dimensions \(d_\mu\) for \(\mu<1\) and `0` otherwise; in particular
   `W'` has all slopes `< 1`.
4. `Y = G₁ W'` is a retract of `X` (functoriality of `G₁`), so the stalk map of `G₁ i` is
   injective and \(r(Y) \le r(X) = r\). No additivity of the transforms is used.
5. `G₂` and `G₁` lift the same phase, so the monodromies of `G₂ W'` and `Y` are equivalent. The
   exchanged composition gives \(a'^*F_2(G_2 W')(1) \cong W'\), and (2.5.5) for the input
   `G₂ W'` with the invariance of the correction gives \(\sum_{\mu<1} d_\mu = r(Y) + s(Y)\) and
   \(\sum_{\mu<1}\mu d_\mu = s(Y)\).
6. `le_of_slope_sums` gives \(r \le r(Y)\), so \(r(Y) = r(X)\), the stalk map of `G₁ i` is
   bijective and `Y` has the slopes and Swan conductor `s` of `X`
   (`fieldMonodromyEquivOfBijective`).
7. Then \(\sum_{\mu<1} d_\mu = r + s = \sum_\mu d_\mu\), so \(d_\mu = 0\) for \(\mu \ge 1\)
   (`eq_zero_of_slope_sums_eq`), which is `endLisseSlopesLessThanOne` by
   `endLisseSlopesLessThanOne_iff`.

`localFourierSlopeLessThanOneReduction` applies this to the lifts given by the two composition
statements and takes `W = F₁ V` with the identification of the lift.

The route described on the page of the module `LocalFourierInverse` splits off the part of
slopes \(\ge 1\) and kills it with the vanishing (2.5.4) of \(\mathcal F^{(\infty',0)}\). The
argument here replaces that step by the inequality \(\mu d_\mu \ge d_\mu\) for \(\mu \ge 1\),
so the vanishing statement `LocalFourierInfinityZeroVanishingStatement` is not a premise.
