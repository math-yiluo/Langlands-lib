# Regrouping at the selected sites of the critical comparison

`CriticalChosenStatement` separates the ordinary regroupings on the
selected sites from the treatment of all remaining sites. It is an
internal consequence of the definitions of `CriticalTrace.Pair` and
`CriticalRow.Branches`. The distinction between a single selected site
and a pair comes from the critical comparisons of Arthur, *The Endoscopic
Classification of Representations*, §6.4, pp. 330–332, and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv:1206.0882v5, §7.4, pp. 201–204.

Fix a realization of the row at a distinguished simple site $e$ and
criteria `tests` on this family. Supply a function $χ$ on the simple
sites. The intended label is the determinant character. Only equality
of labels is needed here. With `tests.chosen χ e` each selected
regrouping must satisfy the original `regroup` condition and the site
must have label $χ(e)$. The `other` condition in these modified criteria
is vacuous.

Assume the row satisfies `Branches` for these modified criteria. The
original `other` condition is required separately as follows.

* In the regular case with at least two blocks it holds off $e$.
* For each $b ≠ e$ with $χ(b) = χ(e)$ it holds off $\{e,b\}$.
* In a nonregular case outside `Single` it holds off $e$.

Then the row satisfies `Branches` for `tests`. This implication keeps
the same family, place data and tests on the selected sites. In
particular, it does not by itself prove the off-site conditions.
