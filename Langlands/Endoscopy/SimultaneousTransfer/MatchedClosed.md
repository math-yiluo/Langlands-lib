# The rationally matched locus is closed in the strong rows

For `LocalMatching` over a nonarchimedean local field of characteristic
zero, `isClopen_matchedRows` says that admitting a rational match is both
open and closed in the space of strong auxiliary rows. This is a local
consequence of the diagram and measure hypotheses, motivated by
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96).

Write $\pi$ for the auxiliary projection. Fix a neutral map $f$ at a
matched point $b$. For any strong row $d$, `f.translationDomain d` consists
of rows $c$ such that
$$\pi(d)=f(a)\pi(c)$$
for some rational point $a$ of the source neutral centralizer at the
chosen match for $b$.

* If $b$ is in the regular slice at $d$ and $f$ is open, the domain
  contains all sufficiently near rows $c$ in that slice. Indeed
  $\pi(d)\pi(c)^{-1}$ tends to one and belongs to the target neutral
  centralizer at $b$ by `RegularSlice.project_mem`. The image of $f$
  contains a neighborhood of one there.
* If $c$ is matched and in the slice at $b$, membership in the domain
  implies that $d$ is matched. Choose an open neutral map at a match for
  $c$. `MatchCoordinates.withTarget` allows the two diagrams to have the
  same target conjugator. `NeutralMap.rational_sourceChange` and
  `MatchCoordinates.shift` then give a rational match for $d$ by
  translation. Its regularity follows from strong regularity of the row.

Thus if $d$ is unmatched, either its slice has no matched row or a single
matched $b$ supplies an open map excluding matches near $d$ in the slice.
`near_of_slice` and geometric invariance of the matching locus extend this
exclusion to a neighborhood in all strong rows. Together with
`isOpen_matchedRows` this proves the assertion without a variation
hypothesis on factors.

On the unmatched neighborhood all sums vanish and the zero stable test
works. Under the additional `SliceVariation` hypothesis, the corresponding
results on matched neighborhoods give `locallyConstant_rows` and
`matches_near_any` at every strong row. The latter allows the stable test
to depend on the neighborhood.
