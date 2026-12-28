# Pinned descent with separate Haar factors

This criterion combines the measure comparison of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4 and §5.3, with
the descent and stable subtraction in §§5.4 and 6.3. It applies to one
regular argument and its auxiliary translates. For each pinned standard
family the positive scalar used here is
\[
 m=\frac{1}{n}\sum_{y\in\mathrm{Fin}(n)}\frac{1}{r_y},
\]
where \(n>0\) is the number of surviving twists and \(r_y\) is the
projected compact mass in `PinnedStandardFamily.ratio`. Its complex
image is the coefficient of `PinnedStandardFamily.transferred`.

`PinnedHaarExpansion` supplies the main compact Lie datum, the matching
of its lifts with preservation of the two center indices, and the
trivial lift rows of the auxiliary data. It includes the pinned families
and the choice of translate used to evaluate each raw group term.
`HaarLink` is required both at a root and when a proper lift recurs
as the distinguished lift of its child. It compares the two sets
of Levi parameters, indices and ordinary Lie charts using the actual
factors of the two families. In particular the factors need not agree.

`withVolume_descent` multiplies the compact Lie identity by \(m\) and
distributes it over the lift sum. At each auxiliary node `StandardLift.raw`
identifies the left side of this formula with the raw group integral.
The comparison on proper lifts now allows `stableLiftDescent` to cancel
the proper terms, using the inverse center indices in the recursion.
The comparison at the root identifies the remaining term with the
corresponding scaled inner value for the main datum. Reindexing by the
main lift bijection and applying the main compact Lie identity gives
`identity`.

`local_identity` specializes both Lie inputs at the main datum and
every auxiliary node via their local models. It assumes the residue
characteristic is greater than two, the common `WaldspurgerGood` bound,
facet independence, and the standard and paired sources of those
models. This is conditional on the specified pinned expansions and
measure comparisons. It does not establish them for all regular inputs.
