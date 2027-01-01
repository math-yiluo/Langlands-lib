# The rational model of a particular twisted space

`DescentGeometry.Host X` retains exactly the witnesses of
`Triplet.Particular` as data. In Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, III.6.2, pp. 379–382, one starts
with a split simply connected group `H` over a finite extension `E` and
an automorphism `θ` preserving its pinning. The models on p. 382 have
the diagram and order prescribed by `Triplet.ParticularDiagram`. Vol. 2,
VII.3.3, p. 790, applies the construction over a number field.

The triviality `X.a = 1` concerns the given cocycle. The point `a` of
`Host X` is instead a rational point of the underlying group. With the
convention of left multiplication in a twisted space, conjugation by the
new origin acts by the twist followed by the inner automorphism of `a`.
The isomorphism `e` identifies that composite with restriction of scalars
of the automorphism of `H`. This is an equality over the original number
field, before passing to the algebraic closure.

`ParticularHostStatement` asks for the equivalence with nonemptiness of
this data and the positivity of the Lie dimension of the given simply
connected cover of the derived group. Positivity is a consequence of the
nonempty simple diagram of the split factor, which survives in every
geometric factor of the restriction of scalars. It uses the particular
hypothesis alone. This module states the result.
