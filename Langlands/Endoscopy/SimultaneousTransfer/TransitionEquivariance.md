# Weyl equivariance of transfer at a proper pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2 p. 59 describes the Weyl subgroup attached to a pair.
The passage to invariants in I.4.12 p. 97 uses compatibility of transfer
with Weyl actions. This module proves the equivariance for the stabilizer
of one label as represented by the data of
[TransitionWeyl](TransitionWeyl.md). It works over a nonarchimedean local
field of characteristic zero.

## The row comparison

Let $A$ be a matching for a twisted Levi $M$ and an auxiliary target $V$.
Assume `RowLaws`, an occurrence in an ambient matching $B$ satisfying
`LeviMatching.Compatible`, and `Automorphisms` of $A$ with `Lifts` to the
rational twisted normalizer. For a representative $g$ write $n$ for such
a lift, $U_{[n]}$ for its action on source orbital classes and $S_g$ for
the transition on stable classes. `LocalMatching.Automorphisms.restricts`
proves `Matching.Restricts` for this pair of maps without using existence
of matching test functions.

Take a target row $q$ in the common strong locus and in the interior of
the second projection of the pairing relation for $g$. This set is dense
by the two density hypotheses. Local constancy makes evaluations there
separating. Choose a paired $p$, also a row by alignment. The source chart
of $g$ sends the locus for $p$ bijectively to the locus for $q$.
`SourceLevi.normalizerEquiv` pairs their chosen rational orbit
representatives by using the inverse chart. For each representative $y$
over $q$ there is a corresponding $x$ over $p$ and a rational $z$ in the
Levi such that, in twisted conjugation notation,

$$z^{-1}xz=n^{-1}yn.$$

Coverage of each transversal gives existence and surjectivity of the
pairing. Separation of its orbits and transport of conjugation by the
chart give injectivity. The argument also works for two empty transversals.

The common row comparison `Compatible.classes` shows that $y$ is regular
in the ambient space, so the normalized orbital formula `Normalizer.eval`
applies. Let $c(p,x)$ denote the full matching coefficient, including the
twisting root and the reciprocal component index. Write $w(p,q)$ for the
transition weight. The two term identities, with $a$ a source class, are

$$
 d=\omega_M(z)\omega(n)^{-1},\qquad
 I_x(a)=d\, I_y(U_{[n]}a),\qquad
 c(q,y)=w(p,q)c(p,x)d.
$$

Indeed the component indices agree by comparison with the ambient
centralizers and transport under rational conjugacy. The factor law at
$z^{-1}xz$ contributes $\omega_M(z)$, while the chart change contributes
$w(p,q)\omega(n)^{-1}$. The inverse character for $nyn^{-1}$ is an
explicit lift hypothesis. See [PairAction](PairAction.md) for its relation
to I.2.1 p. 28, I.2.4 p. 34 and the multiplier printed on p. 59. The
orbital formula gives the reciprocal change when evaluating the moved
source class. `LeviMatching.reindex` now compares the two sums after
scaling the first coefficient vector by the unit $w(p,q)$. Its support
is unchanged. `Symmetry.eval` supplies the same weight on target rows.

## Transfer and invariants

Given `ExistsMatches` for $A$, `equivariant` applies `rowRestriction`
to obtain $S_g T=T U_{[n]}$ for the resulting transfer $T$.
For a `LocalFamily.Transitions` with compatible family, coverage and the
proper label supply an occurrence and hence an ambient coherent measure
system. `lower_equivariant` uses that occurrence in the proof only.

The kernel of the normalizer projection acts trivially on transferred
classes. `lowerTransfer` therefore takes values in `kernelFixed` of
[TransitionInvariants](TransitionInvariants.md). `lowerTransfer_weyl`
intertwines the action of the Weyl image with `onKernelFixed`.
`transfer_fixed` sends a class fixed by this image into the diagram's full
fixed subspace at the label. `transfer_constant_fixed` applies this to
normalized source constant terms by `weylAction_constant`.

These conclusions concern the given transition groups. Identifying them
with all endoscopic equivalences, transporting between distinct labels,
and proving existence of matching tests are separate inputs to the full
simultaneous transfer argument.
