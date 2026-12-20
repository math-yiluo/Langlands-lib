# Proof that restriction preserves the returning sets

`corootFibres` proves `CorootFibresStatement`. Write $Q_r$ for the
nonzero restrictions of $P$ along $r$. For a signed coroot $\alpha$,
$r\alpha\in Q_r$ forces $\alpha\in P$. Indeed, if $-\alpha\in P$,
then $-r\alpha$ also lies in $Q_r$, contrary to sign separation. This
is the sign test `of_pos`.

`Step.maps_pos` chooses a positive preimage of a positive weight.
Its transform is a signed coroot with nonzero restriction by the step
hypotheses. Either sign thus gives a signed target weight. `Step.maps`
handles a negative source by negation.

If $\alpha$ has signs $+,-,+$, its first restriction is nonzero since
otherwise $a\alpha$ would be positive. The two nonvanishing conditions
and commutation with restriction give the same three signs for its
weight. In applying the second nonvanishing condition one uses the
positive weight $-u(r\alpha)$. This proves `restrict_returning`.
Conversely, for a returning weight and any positive coroot above it,
apply the sign test at the second and third stages to $-a\alpha$ and
$b(a\alpha)$. This proves `full_fibre`. Every positive weight has a
positive preimage, so the image of the returning set is exactly the
returning weight set.

Finally a symmetry of restriction sends each positive fibre above a
positive weight into itself, again by the sign test. Injectivity gives
equality of the finite sets by cardinality (`Symmetry.image_fibre`).
Replacing the full fibre by the returning fibre proves the last claim.
