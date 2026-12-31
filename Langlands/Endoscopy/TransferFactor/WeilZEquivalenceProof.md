# Relative transfer factors under compatible lifted equivalences

`Weil.zEquivalence` proves [Weil.ZEquivalenceStatement](WeilZEquivalence.md)
over a nonarchimedean local field of characteristic zero. Fix the rational
pairs $(h,g)$ and $(h',g')$ in $H_1(F)\times G'(F)$, with the second pair
matched. Two simultaneous lifts $z,w$ satisfying the stated compatibilities
give equal relative values whenever both values are witnessed.

This is the compatible dual conjugation case of Langlands and Shelstad,
*On the definition of transfer factors* (1987), §4.4, pp. 33–34, applied to
the relative factor of §3.7, p. 28
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
At each level [IsEquivalence](../Data/Basic.md) takes the multiplier in
the center of the ambient dual group, a special case of §1.2, pp. 5–6.
The statement supplies the lifted equivalence by $y$ as well as its
compatibility with the equivalence by $x$ downstairs.

## Common matching lifts

For $t\in G'_1(F)$, [IsImageLift](WeilZExtension.md) tests that $p'(t)=g$
and that $h$ is an image of $t$ upstairs. The two projections $p'$ agree.
The image test uses the same inner twist, pinnings and map of cocharacter
lattices. To compare the maps, `transport_pinnings` first identifies the
pinnings. The heterogeneous equalities for the lattice map and the dual
torus embedding then become ordinary equalities. Only the lattice map
enters the image test. Thus the same $t$ works on either side, for either
pair.

If $(h,g)$ has no matching lift for $z$, it has none for $w$.
[zero_of_no_match](WeilZRelativeProof.md) gives zero for each value.

## Evaluation in the lifted groups

Otherwise choose a matching lift $t$ of $g$ and take a matching lift $t'$
of $g'$ from the witness for $z$. Apply [at_lifts](WeilZRelativeProof.md)
to both witnesses at these same points. Their strong regularity follows
from that of $g,g'$ by [regular_lift](WeilZRegular.md).

Keep the second cochain as a separate variable while identifying the
twists. Rewrite the pinning of the simply connected cover, the torus
pairings, the reciprocity maps and both Weil sections. Apply
`transport_pinnings` again, now to the second inner-form value. Its dual
torus embedding and both sections are conjugates by $y$ of those for $z$.
[innerFormRelativeFactorEquivalenceCharZero](WeilInnerEquivalenceProof.md)
therefore gives equality, allowing the two cochains to differ.

Once both witnesses and the equivalence upstairs are given, the proof
needs no further use of $x$, its image under the dual inclusion, or the
equality of the projections to $H$. The witnesses already supply the
regularity conditions on the projected endoscopic points.
