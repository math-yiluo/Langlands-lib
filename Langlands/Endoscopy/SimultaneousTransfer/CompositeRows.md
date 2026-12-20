# Composing local matching rows and adding descents

The construction of local transfers in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.4.12, pp. 99–100, uses standard
and nonstandard transfer followed by a finite sum with nonzero scalars
in (9). This module isolates the linear calculation on [matching
rows](../SimultaneousTransfer.md). It takes the local transfers, including
any identifications of centers, as inputs. It does not construct the
underlying Lie algebra data or assert the geometric comparison in (9).

`Matching.substitute` sends a finite coefficient vector to the corresponding
linear combination of another family of finite vectors. Repeated indices
add, so cancellations are allowed. `expand` evaluates the result against
an orbital family. For two successive matching problems $m,n$,
`Matching.composite` keeps a regular row of $n$ exactly when each index in
its coefficient support is regular for $m$. Substitute the corresponding
rows of $m$. The extension by zero elsewhere is immaterial since the sum
uses only the support. On a test matched by $m$, `composite_apply` gives
the row of $n$ on that matching test. Choosing matches successively proves
`composite_exists`.

`Matching.SumData` takes finitely many such local pairs, each ending in
the same target. Each has its own linear descent of ambient tests,
nonzero scalar and finite coefficient vectors expressing local orbital
functionals in ambient coordinates. `SumData.Descent` requires this last
identity on tests only for the indices occurring in the composite rows
on the common regular set. `SumData.rows` substitutes those vectors and
adds with the prescribed scalars. Expansion and the descent identities
prove `formula`. For each ambient test choose the two successive matches
for each descended test. Their weighted sum realizes all the resulting
rows at once, proving `SumData.existsMatches`.
