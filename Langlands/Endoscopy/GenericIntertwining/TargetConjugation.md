# Returning an intertwining integral to its prescribed target

This is a change of representative in the reduction of AGIKMS v3, §§2.1–2.3. Write \(a\) for the lift into the intermediate target, \(b\) for an element carrying that entire parabolic decomposition to the final one, and \(w=baz\) for the chosen direct representative. The discrepancy \(z\) is in the center of the source Levi.

Conjugation by \(b\) takes the first target radical to the final target radical. Since \(z\) normalizes the source radical, the subgroups divided out also correspond. `Conjugator.targetQuotient` is the resulting homeomorphism of the two possibly nonnormal quotients. `targetMap` applies left translation on the induced representation followed by the actual inducing-space correction for \(z^{-1}\), including the normalized inducing character.

For a representative \(y\) of the first quotient the new argument is
\[
 w^{-1}(byb^{-1})x=z^{-1}a^{-1}yb^{-1}x.
\]
`realizes_target` uses covariance for the first factor and change of variables for the smooth weak integral. The correction acts on the represented value as well. With a closed source Levi, smooth inducing action and the pushforward equality of the chosen measures, `eq_target` identifies an independently given integral operator by uniqueness. Finally `target_coefficient` pulls the final functional back through the whole target map, so a comparison in the intermediate model implies the prescribed coefficient identity. No invariance of the final functional under a change of lift is assumed.
