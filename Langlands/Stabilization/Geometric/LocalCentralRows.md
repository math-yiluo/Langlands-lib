# Testing unipotent vanishing on the quotient of the centre

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–28 uses translates indexed by $Z(G,F_v)/Z(F_v)$ in the definitions
of $\mathcal H^0$ and $\mathcal H^{00}$. Here `G.CentralQuotient` is the
quotient of the rational points of the scheme centre by the subgroup
`G.Z` of the central character. We work with an untwisted source, a choice
of neutral measures compatible with translation, a basis of the distributions
over the identity and a specified subset of parabolic basis labels.

For a rational central point $w$, `unipotentRow` applies the translate of
the $j$-th basis element to the compact orbital class at the height of the
semisimple parameter of $w$. Write this value as $U(w,j,f)$. The formula
`row_slice` says that using any other height gives zero. For $z\in Z(F_v)$,
`row_translate` proves

$$U(zw,j,f)=\zeta_v(z)^{-1}U(w,j,f).$$

Indeed every element of the height image is realized, so translation of a
slice at $t+H_G(z)$ yields the slice at $t$ times the inverse character.
Apply the pullback composition identity and evaluate against the basis
element. Both sides are functions of $t$ supported at single heights. If the
heights agree, evaluating there gives the formula. If they differ, evaluating
at each shows that both values vanish. Thus the comparison uses only the
factorization of the height on the regular locus built into `SourceHeight`.

Two lifts of one class differ by multiplication by such a $z$, and the
character factor is nonzero. Hence `row_vanish_iff` permits every choice
of representatives. For any section of `centreClass`,
`zeroTests_iff_quotient` tests vanishing just on the parabolic labels at
these representatives. `doubleZeroTests_iff_quotient` uses all labels, and
`unsZeroTests_iff_quotient` adds vanishing of every stable regular evaluation
to the parabolic condition. The basis family in all three statements is
`TranslatedUnipotent.ofBasis`.
