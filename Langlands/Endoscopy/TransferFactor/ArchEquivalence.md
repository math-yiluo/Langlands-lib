# Equivalence of transfer factors at infinite places

The assertions in `Arch.Weil` use Langlands and Shelstad, *On the definition
of transfer factors* (1987), §§1.2–1.3, 3.7 and 4.4, especially the
comparison on p. 34. They concern ordinary matrix data over a
characteristic-zero field $F$ isomorphic to $\mathbb R$ or $\mathbb C$,
with separable closure $K$. Use the [equivalence of §1.2](WeilLSEquivalence.md).
In particular $x\in\widehat G$ conjugates the extensions and
$$x s_D x^{-1}\in Z(\widehat G)Z(\xi_E)^\circ s_E.$$
The [transport on points](WeilPointTransport.md) requires an
$F$-isomorphism $\alpha:H\to J$ compatible on the pinned tori with $x$.
Both statements include compatible self-equivalences acting on the
endoscopic arguments. All values use the same absolute value and the
[archimedean factors](ArchFactors.md).

`LSPointEquivalenceStatement` takes the fixed [Weil transfer data](WeilRelativeStatements.md)
for $D$ and conjugates both sections by $x$. For strongly regular $g$ in
the quasi-split group, the products at $(h,g)$ and $(\alpha(h),g)$ agree.
For a geometric inner twist and strongly regular $g,g'$ on the inner form,
the relative values at $(h,g;h',g')$ and $(\alpha(h),g;\alpha(h'),g')$
agree, allowing different cochains realizing the twist.

`LSZPointEquivalenceStatement` compares [simultaneous lifts](ArchZExtension.md).
The source inclusion of L-groups sends $(x,1)$ to $(y,1)$ for a lifted
equivalence $y$ satisfying the same multiplier condition upstairs. The
compatible lifted isomorphism $\beta:H_1\to J_1$ covers $\alpha$. The
projections on the inner forms, lifted twist, quasi-split pinnings and
lifted simply connected pinning agree. The lattice maps use common target
coordinates. The pairing and reciprocity maps agree and $y$ conjugates
the two lifted sections. The conclusions are equivalence of the tests of
strong $G$-regularity, equivalence of the matching conditions on each
possible point lift and equality of the witnessed relative values under
$\beta$ on both endoscopic arguments. This includes the case of value zero
when the first pair has no matching lift.

The assertions compare given evaluations and compatible presentations.
They do not construct the isomorphisms or compare arbitrary changes of a
lifted embedding by a central cocycle.
