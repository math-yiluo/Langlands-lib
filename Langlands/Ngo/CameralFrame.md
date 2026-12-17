# Frames and split cameral lifts

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 2.4.4 on p. 35
and the proof of Proposition 2.5.1 on pp. 37–38, uses the cover obtained
by taking a trivializing torsor together with the split Cartan. The module
works with an étale right torsor $Q$ under $E$ equipped with a change of
structure group to the torsor defining the twisted characteristic base.
This includes the case of a common frame torsor for endoscopic transfer.

For a parameter $c$ on a test scheme $T$ over the base, `Frame A δ c`
consists of a section $s$ of $Q$ and a split Cartan point $x$ over $T$.
The image of $x$ in the split quotient must give $c$ in the frame induced
by $s$. The map `lift` recovers the corresponding point of the twisted
Cartan. `lift_cover` gives its image in the twisted quotient.

`weyl` translates $x$ by the inverse Weyl element, preserving the quotient.
`change` changes $s$ by right translation and compensates by the inverse
outer action on $x$, preserving the twisted lift. Combining these gives
`move` for the semidirect product of the Weyl group by $E$. `move_x`
computes its effect on $x$ as the inverse of the action through `weylLift`.
This formula and the right torsor law give `move_one` and `move_mul`.
Restriction of pairs commutes with the action and with passage to
the twisted lift by `restrict_move` and `restrict_lift`.
