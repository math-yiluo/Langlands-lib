# A regular cocharacter fixed by an automorphism preserving a Borel pair

`invariantBorelExistence` proves `InvariantBorelExistenceStatement` over
an algebraically closed field of arbitrary characteristic. The construction
is a cocharacter version of the first step of Lemma II.1.1 of Labesse,
*Stable twisted trace formula, elliptic terms* (2004), p. 483. It provides
the invariant direction used to choose a maximal torus for Proposition
III.3.4, p. 501.

Let \(a\) preserve the Borel pair \((B,T)\) in the connected reductive
group \(G\). We seek a cocharacter fixed by \(a\) whose dynamic parabolic
and centralizer are represented by the given embeddings of \(B\) and \(T\).

## A cocharacter for a pinning

Since \(T\) splits, `splitPinningExistence` gives a pinning of \(G\).
Write \((B_-,T_0)\) for its negative Borel pair. By
`PinnedTwist.exists_pinned` we can write \(a=\operatorname{Int}(q)\circ f\)
where \(f\) preserves the pinning and \(q\in G(k)\).

The lemma `DiagramPinnedNormalizerProof.exists_regular_fixed_dominant`
gives a regular cocharacter \(\nu\) of \(T_0\) fixed by \(f\) and
nonnegative on the simple roots. Its construction uses the sum of the
positive coroots, which \(f\) permutes. This avoids any finiteness
assumption on the action on the connected centre.

Set \(\chi=-\nu\), viewed as a cocharacter of \(G\). Its centralizer is
\(T_0\) by `genericCentralizer` and `maximalTorusCentralizer`. The lemma
`negative_parabolic` identifies \(P_G(\chi)\) with \(B_-\).
Indeed, `pos_iff_height` shows that a root pairs positively with \(\nu\)
exactly when its height is positive. Thus \(-\nu\) and the negative of
the pinning's chosen positive cocharacter have the same nonnegative
roots. The two inclusions furnished by `relativeRootSignInclusions`
identify their parabolics.

## Transport to the specified pair

In `of_pinned_twist`, choose \(x\) carrying \((B_-,T_0)\) to \((B,T)\)
by conjugation. Since \(a\) preserves the latter pair and \(f\) preserves
the former, \(x\) and \(q f(x)\) send the former pair to the same pair.
`PreservedPairCentre.conjugated_range` gives these equalities of images.
By `PreservedPairCentre.pair_centralizes`, conjugation by
\(x^{-1}q f(x)\) acts trivially on \(T_0\). In particular it fixes
\(\chi\). Since \(f\) fixes \(\chi\), `conjugate_fixed` gives
\[
 a\circ\operatorname{Int}(x)\circ\chi
   =\operatorname{Int}(q f(x))\circ\chi
   =\operatorname{Int}(x)\circ\chi .
\]
Finally, the dynamic parabolic and centralizer commute with transport
by an isomorphism. The two isomorphisms from Borel pair conjugacy
identify the transported subgroup functors with the images of \(B\)
and \(T\) on all test schemes. This gives the required
`InvariantBorelDirection`.
