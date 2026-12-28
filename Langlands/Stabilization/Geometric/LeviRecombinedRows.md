# Stable rows with independently varying local labels

For the products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, a germ in several variables requires independent variations
of the local arguments. This module relates those variations to
the diagonal evaluation of a regular stable class on the height domain.

Assume the measured indices cover the local regular points.
`localChoices` chooses one measured representative of each projected
ordinary orbit. The choice uses only the orbit and the place. The
proof that a global regular class projects onto the orbit has no
effect on the choice. Supply a nonzero scalar for each measured
local index. `localRatios` uses the scalar at the chosen representative,
and `localSum` uses its reciprocal as the coefficient in the finite
row. Two equal projection sets give equal rows by reindexing the sums.

Take a tuple \(t\) of global regular stable classes and use the row
of \(t_i\) at place \(i\). Suppose \(V\) contains all infinite places.
If all terms of the row product lie in the central height domain,
select one ordinary projection at each place and use the corresponding
measured points to witness `MeetsHeight`. For a single component,
the converse follows by recombining the projections into a class
\(\delta\). The rows agree at every place with those of \(\delta\),
and all combinations of the projections of \(\delta\) are admissible.
This proves `row_meetsHeight_iff`. The same equality of rows proves
`tensor_recombine` for every table of measured values.

Finally, assume the central and splitting conditions for the
single-place span and a regular normalization of the distribution
basis. Suppose the ratio of measured to basis normalization at an
allowed tuple is \(a_\delta\) times the product of the chosen local
ratios. `recombined_read` identifies the value of the tensor row at
\(t\) on any representative in that span with \(a_\delta\) times
the regular stable integral at the recombined class of the restricted
representative. The proof applies the diagonal comparison after
`tensor_recombine`.
