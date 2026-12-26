# From relative root signs to the Whittaker cell conditions

`rationalHeredity` combines the rational Bruhat decomposition with
`bruhatGeometry`. Write \(B=P_\nu\), \(U=U_\nu\), \(P=P_\zeta\),
and \(\bar P=M\bar N\) for the opposite parabolic.

## The cover

Positive-root induction (`positiveRelativeRoots_induction`) extends
nonnegative pairings from the simple roots to all positive roots. Since
\(\nu\) is generic, the root-sign criterion for inclusion of dynamic
parabolics (`relativeRootSignInclusions`) gives \(B\le P\).
The projection of \(B\) to its Levi expresses every element as \(zu\)
with \(u\in U\). By `genericCentralizer` this Levi is the centralizer
of \(T\). Conjugation by a normalizer point preserves this centralizer,
which lies in \(P\). The rational Bruhat theorem (`rationalBruhat`,
`finite_rationalBruhatDoubleCosets` and `exists_bruhat_factorization`)
gives finite \(B\backslash G(k)/B\) and supplies a rational normalizer
representative in each coset. This proves `BruhatCover`.

## The open cell

For a normalizer point \(n\) such that \(-n^{-1}\zeta\) is dominant,
the same inclusion criterion gives \(B\le n^{-1}\bar P n\).
Reverse inclusion of the unipotent radicals follows from the
root-sign and root-negation theorems
(`Dynamic.unipotent_le_of_parabolic_le_of_rootSigns` with
`relativeRootSignInclusions` and `relativeRootNegation`). Thus
\[
\bar N\ \subseteq\ nUn^{-1}\ \subseteq\ \bar P.
\]
The open cell \(P\bar N\) is open in \(G(k)\)
(`isOpenEmbedding_openCellMap_rationalPoint`) and dense
(`Aubert.General.RepresentedParabolic.dense_range_dynamicOpenCellMap`).
Applied to \(n=w\), the inclusions show that the open set \(P\bar N w\)
lies in \(PwU\) and contains \(w\). Left translation by \(P\) and
right translation by \(U\) give open neighborhoods throughout \(PwU\),
so \(PwU\) is open. For any such \(n\), the dense set \(P\bar N n\)
meets \(PwU\) and is contained in \(PnU\). Hence \(n\in PwU\).

If \(pw=wu\), then \(p=wuw^{-1}\in wUw^{-1}\subseteq\bar P\), so
\(p\in P\cap\bar P=M\). The proof of this equality
uses the opposite decomposition and \(\bar N\cap P=1\).
Consequently \(q(p)=p\in V\) and \(\psi(q(p))=\chi(u)\). Each \(m\in V\)
occurs by taking \(p=m\) and \(u=w^{-1}mw\).

## Remaining representatives and topology

If \(n\notin PwU\), the preceding density argument shows that
\(-n^{-1}\zeta\) is not dominant, so some simple \(\alpha\) has
\(\langle\alpha,-n^{-1}\zeta\rangle<0\), that is,
\(\langle n\alpha,\zeta\rangle>0\). Nondegeneracy of \(\chi\) gives
\(u\) in the root subgroup of \(\alpha\) with \(\chi(u)\ne1\).
Conjugation by \(n\) carries \(u\) into the \(n\alpha\)-root subgroup
(`RelativeRoot.normalizer_conj_mem`), which lies in \(N\) by the strict
pairing (`RelativeRoot.subgroup_le_dynamicUnipotent`).
This verifies the last representative test in `bruhatGeometry`.

The rational point topology is locally compact, Hausdorff, totally
disconnected and second countable, hence σ-compact. Closedness of the
dynamic subgroups, compact containment for the contracted radical
(`compact_containment`), and compactness of the parabolic quotient
(`BruhatTits.dynamicParabolicQuotientCompact`) give the remaining
hypotheses.
The proof takes compact representatives for the left quotient in the
whole group. `bruhatGeometry` supplies the ordered cells and triviality
of the positive half modulus on the stabilizers.
