# Corresponding points for simultaneous z-extensions

`Weil.ZPointEquivalenceStatement` applies the isomorphisms of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§1.2, pp. 5–6, to the [simultaneous z-extension](WeilZExtension.md) in
§4.4, pp. 33–34. Work over a nonarchimedean local field of characteristic
zero with ordinary matrix data. The quasi-split group $G$, its inner form
$G'$ and their auxiliary groups $G_1,G'_1$ are common to both presentations.

## Compatible presentations

Use $F$-isomorphisms $\alpha:H\to J$ and $\beta:H_1\to J_1$ such that
$p_J\circ\beta=\alpha\circ p_H$ for the two endoscopic projections.
Require [torus compatibility](WeilPointTransport.md) for $\alpha$ with
$x$ and for $\beta$ with $y$. The two maps $m,m_1$ are the target
cocharacter maps viewed in the common quasi-split lattices after
identifying the corresponding pinnings. The matrix equivalences have
$y$ lifting $x$ through the first inclusion of L-groups. Both use
[the ambient dual center](../Data/Basic.md) as multiplier subgroup.
This specializes LS §1.2(iii), which also permits a multiplier from the
identity component of the centralizer of the target extension.

Identify the projection on the inner form, the lifted twist, the two
quasi-split pinnings, the lifted simply connected pinning, the pairing
family and the reciprocity maps. Conjugate both lifted Weil sections by
$y$. There is no comparison here of arbitrary changes to a lifted
L-embedding by a central cocycle. Self-equivalences with compatible lifts
are included, acting on the lifted endoscopic points by $\beta$.

## Regularity, matching and evaluation

The first conclusion identifies the tests of strong $G$-regularity of
$p_H(h)$ and $p_J(\beta(h))$. These tests use existence of a strongly
regular quasi-split image as in §1.3. The second says that for each
$g\in G'(F)$, precisely the same points of $G'_1(F)$ are matching lifts
for $(h,g)$ as for $(\beta(h),g)$. They project to $g$ and match the
indicated endoscopic point upstairs.

Finally, any witnessed relative values for $(h,g;h',g')$ and
$(\beta(h),g;\beta(h'),g')$ agree. The reference pair must match.
For a matching first pair the common convention upstairs is §3.7, p. 28,
with the ratio of $\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$
multiplied by relative $\Delta_{III_1}$ once. The splitting remark after
the display in §3.7 and its quasi-split specialization specify the first
denominator as $\Delta_I$. The prescription on p. 33 gives zero when
there is no matching lift of the first pair. This statement compares
evaluations for the given auxiliary groups and equivalences and makes
no assertion that they exist.
