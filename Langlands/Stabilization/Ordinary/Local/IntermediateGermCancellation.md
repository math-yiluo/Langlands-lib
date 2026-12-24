# Cancellation of intermediate Levi terms

Arthur, *A stable trace formula III*, §3, pp. 30–31, compares two expansions
in (3.3). For a strictly intermediate Levi the lower germ is compared by
induction on the ambient group, while the upper weighted distributions
are compared by induction on the Levi. `IntermediateGermCancellationStatement`
implements that step for nonarchimedean source spaces, using the
distribution formulation of Mœglin–Waldspurger, vol. 1, II.2.

`endoscopicMiddle` and `invariantMiddle` sum the composites of the
upper weighted distributions with the lower germ representatives in
a finite family of `GermPairTerm`s. These terms specify the lower and
upper induction data, support restriction and the selected domains of
the induction hypotheses. `PairedGermExpansion` asks that these sums,
together with the ordinary diagonal projection and ambient terms
\(g^{\mathcal E},g\), give the respective weighted expansions at the
chosen centres. This condition includes the ambient support of the two
germs. It does not require them to agree.

Given `LocalInductionHypotheses` for `ComparisonAssertion` and
`GermPairAssertion`, the two middle sums agree as distributions on a
common neighbourhood in the equisingular domain. Given the paired
expansions, put \(E=I^{\mathcal E}_M-I_M\) (`weightedDefect`) and let
\(u\) be the ordinary Shalika projection at the source centre. Then for
each fixed ambient quotient test \(f\),
\[
 E(\gamma)(f)=(g^{\mathcal E}-g)(\gamma)(f)+E(u\gamma)(f)
\]
eventually on that domain and on the ambient regular rows. The latter
neighbourhoods can depend on \(f\). Constructing the expansions, proving
the lower germ assertions from integral identities and cancelling the
ambient term are separate steps.
