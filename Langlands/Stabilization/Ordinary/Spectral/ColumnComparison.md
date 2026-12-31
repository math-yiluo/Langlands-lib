# Recovering the compound transfer row from ordinary local columns

This is a conditional step in the finite unitary comparison for Arthur,
*A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89,
Proposition 6.4 and (6.6). The local trace labels of `LocalColumns`
can each contribute their own finite linear combination of ordinary
classes to a branch.

For a branch, `HeightCuts` supplies a measure-preserving map into its
height space and local linear maps from the inducing orbital classes to
the source tests. The limiting form at each place and class must agree
almost everywhere with the stable evaluation after transfer of that
local test. The exceptional set may depend on the class. The regular
invariant forms must twist exponentially, with either a unitary total
twist or a regular convex hull containing a neighborhood of zero.

`HeightCuts.dominated` applies the two majorant criteria at the inducing
tuple whose splitting coefficient is one. `stable_tensor` extends local
compatibility to each fixed tensor by induction. `expansion` then writes
the limiting density as a sum of ordinary columns using support of the
local rows.

For each projected pair, `OrdinaryColumn` compares a column at almost
every height with the middle kernel moments of its proposed ordinary
row. This is an additional hypothesis. `delta_of_columns` needs the
comparison only at tuples with nonzero product of local entries. By
linearity of the ordinary density in the row, the expanded density
agrees with that of `assemble`. Identification on pairs proves equality
of all coefficients. `mixed_columns` supplies the outer separation and
measure formula from a level model and measurable section.

Given the resulting row identities, `recover_columns` uses the product
inverse when the chosen tuple represents the unit row at the desired
class. Applying the linear combination of invariant weighted characters
to the recovered row gives the equality on all ambient tests.
`vanish_columns` proves vanishing of both the row and the transferred
form when each contributing tuple has a zero local entry. Identifying
this condition with geometric or spectral nonrelevance in general still
requires the corresponding local transfer results.
