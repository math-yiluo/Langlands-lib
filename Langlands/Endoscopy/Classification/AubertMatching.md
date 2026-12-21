# Principal rows of rational transfer

`Rational.row` uses the two finite transversals of the matching equation,
with the determinant of the twist included in each source factor.

This specializes `SimultaneousTransfer.MatchingRows` to the trivial source
character and the ordinary auxiliary chart of `AubertRational`. It takes
the regular points, measures, character conditions, convergence, norm data,
factors and representative systems as inputs. The geometric identification
of this datum with a particular principal endoscopic embedding is separate.

For each $δ$ in `N.rows E`, take the stable representatives supplied by
`S` and the source representatives `R δ`. The stable list is nonempty
since the geometric class contains $δ$ itself. The source list can be
empty. `separated` follows from rational uniqueness in the two transversals
and the embeddings `source` and `target`, which preserve the given points.

On the matching locus the source coefficient is
$\sqrt{|N.\mathrm{det}|}\,\Delta(δ,z)$, with the residue-normalized absolute
value of the local field. The nonzero determinant and unit-valued transfer
factor give a unit. Off the locus `scalar` is set to $1$, an unused value.
`scalar_eq` relates the coefficient on the actual representatives to the
extension by zero of `MatchingRows`.

`row_matches` reindexes both sums. On the target it uses `target_value`.
On the source it applies `source_value` to recover the inverse rational
component index multiplying the neutral integral. The identity
`Factors.row_apply` of `MatchingSum` gives exactly the matching equation

$$
(S.\mathrm{tests}\ k).\mathrm{orbital}(δ)(\mathrm{test}\ o\ t)
= (A.\mathrm{matching}\ h\ k\ R).\mathrm{row}(δ)(f).
$$

`matches_rows` quantifies this equivalence over the range of the row map.
