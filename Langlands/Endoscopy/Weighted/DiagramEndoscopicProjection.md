# Endoscopic roots on the indivisible directions

The endoscopic word in the dual normalizer calculation for
Mœglin–Waldspurger I.6.3(13) uses the roots before centralizing the
geometric point. `EndoscopicRoots` is the hypothesis that the supplied
family of quotient characters has the range described by
`DiagramRootOrbit.First` at the identity. The identity is written as
the zero map into the additive form of the unit group. The indexing
family is arbitrary, separate from the roots of the centralizer at a
particular geometric point.

For the based twist, `dualValue` evaluates the dual parameter on a norm
coroot. The result depends only on the indivisible restriction by
`corootNorm_eq`. `first_identity` specializes the first root formula.
At dual value 1 the character is the norm character, doubled when the
restriction is multipliable. At dual value $-1$ a multipliable
restriction contributes its norm character. No other directions occur.
Thus the character on a surviving direction is `endoscopicCharacter`,
the norm character multiplied by `innerPower`.

`endoscopicIndex` maps the supplied roots to their directions. The
multiplicity is positive on the surviving directions, so
`direction_unique` characterizes this map by pullback to the fixed
lattice. `endoscopic_occurs` computes its image, and `endoscopic_injective`
proves injectivity when the supplied indexing is injective. The same
positive multiple relation proves compatibility with a common chamber
and equivariance when the given actions agree on the fixed lattice.
