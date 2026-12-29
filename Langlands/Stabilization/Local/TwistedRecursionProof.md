# Compact rows for modified point integrals

`twistedRecursion` proves `TwistedRecursionStatement`. The point distribution
constructed in `twistedSingular` witnesses the existence required in
`PointFamily.form`. Equality on tests transfers its height multiplier law to
the chosen linear form. Substituting the point evaluation in the two
conjugation laws gives the hypothesis of `compactThetaStatement`. Descent
then gives the recursion and vanishing on conjugation differences.
`recursion_unique` gives uniqueness on the quotient.

For the height law use induction on the ambient Levi. Apply the recursion to
the cut test and to the original test. In each proper term choose a test
representing the compact image. By the cut law the new representative is
obtained by pulling the multiplier back along the height projection.
Induction evaluates it at the height of the point in the lower Levi. The
projection law identifies this scalar with the one in the leading term.
Distributivity over the finite sum finishes the induction.

The uniform compact set in `twistedSingular` bounds the support of each
input form modulo twisted conjugation. Applying `CompactSystem.support` to
the singleton carrying sets propagates this bound through the recursion.
For the ordinary link, descend each ordinary row using the same density
and conjugation hypotheses. `CompactSystem.link` now applies to the given
ordinary expansion and these rows. This uses the finite summation identity
of Mœglin–Waldspurger VIII.1.9(3) on all compact orbital classes.
