# The endoscopic expansion after cancellation

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 16.5 and Theorem 16.6 (p. 152),
Lemmas 16.14–16.15 (pp. 154–155), motivates this identification of
the term left by the peeling argument.

For a root induction $E$, `expansion` takes ordinary values $f$ on its
reachable rows, applies stable subtraction there, and forms

$$ [Z_{M'}:Z_M]\sum_q [Z_{G_q}:Z_G]^{-1}
       \operatorname{stable}(f)(\operatorname{entry}(q)). $$

Here the centres are Galois fixed. The sum runs over every elliptic lift
$q$ in the coset defined by the induction, including distinct lifts with
the same root system.

`Cuts.Centers.endoscopic_top` identifies the endoscopic value of the top
cut with this expression for the restriction of the ordinary values to
reachable rows. The top cut has the full set of roots, hence its quotient
coset is literally the original one and its node function is the original
centralizer function. The proof transports the finite sum along these two
equalities. `StableTower.stable_below` identifies the two stable recursions
at each entry, and factoring out the common Levi index gives the formula.

`LocalData.equation_of_peeling` assumes the fixed-centre conditions of
`Cuts.Centers`, ordinary splitting on the original family and on the
admitted induced systems, the endoscopic comparisons on the whole and
removed blocks at all intermediate Levi subgroups, and nonvanishing at
the bottom on the removed block. `LeviCoset.peel` gives the comparison
on the kept block. Suppose its top ordinary value is the given local
weighted character integral and its ordinary values on the reachable rows
are the local induced integrals with trivial character. Substitution into
the top expansion gives `LocalData.Equation` at the specified parameter.
The argument is conditional and supplies neither the global comparisons
nor the local integral identifications.
