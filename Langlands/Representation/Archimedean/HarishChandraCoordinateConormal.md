# The conormal symbol in smooth coordinates

The infinitesimal conjugation field in a chart is the left regular
frame applied to \((\operatorname{Ad}(g)-1)X\) at the group point \(g\).
To compute this derivative, multiply the commutator
\(g y g^{-1}y^{-1}\) on the right by \(y\). Differentiating the resulting
conjugation map at the identity gives \(\operatorname{Ad}(g)-1\) for the
commutator derivative, since multiplication has derivative addition
at the identity pair. Composing with \(z\mapsto z^{-1}g\) gives the
conjugation orbit map.

`IsCoordinateConormalToConjugation` means that a real coordinate
covector vanishes on all the infinitesimal conjugation fields.

For a finite-dimensional real smooth Lie group with model `I`
satisfying `IsHarishChandraClass I`, the principal symbol of
`harishChandraCoordinateOperator` is real and nonnegative on
every real covector. The polynomial evaluates to a sum of squares
after transporting the covector to the Lie algebra by the invariant
form.

Assume also that `I` is boundaryless, that the group is Hausdorff and
second countable, and that it carries a Haar measure on its Borel
measurable space. Consider a Harish-Chandra regular point in the domain
of a smooth Euclidean chart with smooth inverse. A nonzero real
covector there that vanishes on the
infinitesimal conjugation fields pulls back to a nonzero Lie algebra
covector because the left regular frame is surjective there. This
covector annihilates the image of \(\operatorname{Ad}(g)-1\), which
equals the image of \(\operatorname{Ad}(g^{-1})-1\). Positivity of the
conormal polynomial on that annihilator then gives strict positivity
of the principal symbol.
