# Puncture sections and loops of a pulled-back group

Let $k$ be a commutative ring, $J$ a group scheme over a scheme $Y$, and
$d:\operatorname{Spec}k[[t]]\to Y$ an arc. Write $J_1=d^*J$. Use the test
algebra $k$ over itself. `arcPuncture` is the Laurent series puncture of
this disc, considered over $Y$ via $d$.

`punctureLoop` identifies sections of $J$ on `arcPuncture` with the group
of loops of $J_1$ at this test algebra. `wholeLoop` identifies sections
on the whole disc with positive loops. Both group isomorphisms come from
`Loop.sectionsEquiv`, the comparison of iterated pullbacks, and the disc
point descriptions `Loop.loopEquiv` and `Loop.positiveEquiv`.

`punctureLoop_restrict` proves that restriction on sections corresponds
to the positive-loop map. The pullback projection identifies the two
restrictions before the comparison isomorphism, and `Loop.restrict_positive`
identifies them afterwards. Thus `punctureLoop_integral` characterizes
membership in the image of the positive loops by the existence of an
extension over the disc.

Suppose also that $J\to Y$ is flat and locally of finite presentation.
`punctureLoop_class` computes the Grassmannian class of the pullback of
the trivial torsor with frame induced by a puncture section $v$. It is
`Loop.ofCoset` of the coset represented by `punctureLoop` of $v$. The
comparison of the pulled-back regular torsor with the regular torsor of
the disc group carries the frame to the point defining that coset. This
follows by projecting the pullback lift of $v$ and applying the inverse
of `Loop.loopEquiv`.
