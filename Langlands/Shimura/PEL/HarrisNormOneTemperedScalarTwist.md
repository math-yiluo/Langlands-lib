# Multiplier twists of Harris representations

For \(a\in\mathbb C\), `splitMultiplierCharacter` is
\(g\mapsto\exp(a\log|\nu(g)|)\). It equals \(1\) on the full norm-one
group, including when \(\nu(g)=-1\). On a positive scalar \(r\), the
multiplier is \(r^2\). The restriction of any continuous central character
to \(r=\exp(t)\) is a continuous exponential character of the additive real
line by `Langlands.ContinuousCharacterReal.exists_eq_exp`. Taking half its
exponent gives the required multiplier twist.

`RealRepresentation.twistSplitMultiplier` multiplies each bounded group
operator by that nonzero scalar. The stable subspaces and finite-vector
orbit spans agree with those of the original action. Admissibility follows
by viewing each intertwiner for the twist as an original intertwiner with
its finite-dimensional source twisted by the inverse scalar.

On the finite vectors the Lie action is the original action, transported
through their linear equivalence, plus the complexified multiplier
differential times the identity. The added linear form vanishes on Lie
brackets and is invariant under the adjoint action. To differentiate the
multiplier, the proof writes it as a linear functional applied to
\(g\sigma(g)\), then uses the product rule and the tangent relation. The
scalar derivative gives the twisted action both along compact-subgroup
tangent curves and along exponentials in the full group.

The norm-one action is unchanged, so the matrix coefficients that define
temperedness are preserved under the finite-vector equivalence. The
trace-class integrated operator on the norm-one group is the same. The
full central character is multiplied by the character of the twist.
