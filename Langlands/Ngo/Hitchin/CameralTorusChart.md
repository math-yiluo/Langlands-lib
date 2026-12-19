# From cameral evaluation to a chart on the regular locus

Fix a toral twist $A$ and a commutative group $J$ over its quotient. Let
$e$ be a `Cameral.Evaluation` on $J$ satisfying `e.Regular`. Let $s$ be a
section of the outer torsor on $P$. These data give `cameralTorusChart`, a
`RegularTorusChart` for the regular open and the cover of $A$ before the
line bundle twist.

A frame on a test $V$ consists of a toral lift and a map to $P$. Pull $s$
back by the latter map and use `Cameral.Frame.ofLift` to express the lift
in this frame. This construction commutes with restriction because the
outer section and the lift do. The regularity hypothesis makes evaluation
on the resulting frame a multiplicative equivalence. The naturality field
of $e$ gives the required restriction law.

If $s$ represents the outer torsor and $W$ is a Weyl action for $A$,
`cameralTorusChart_respectsDeck` proves the law for the deck sections
constructed from $s$ and $W$. For a label $(w,d)$, the inverse outer deck
map translates the pulled back section on the right by $d$. The toral
lift changes by $w^{-1}$ in the original frame, by `W.naturality` and
`Cameral.Frame.move_lift`. These two identities identify the moved frames.
The action on characters is therefore exactly `weylLift a` by `e.move`.

The construction combines the regular evaluation of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.4 (pp. 33–37), with the choice
of a lift used in §4.10 (pp. 71–72) and Proposition 5.5.1 (p. 98).
Compatibility with scaling the toral lift and the total group together is
a separate condition for the line bundle twist.
