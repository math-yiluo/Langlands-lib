# A rational subgroup element carries the position into the changed chart

`facetSubgroupCarry` proves `FacetSubgroupCarryStatement` from
`Langlands.Endoscopy.Weighted.FacetPositionDescentInputs`.

The proof supplies `facetSubgroupApartment` to `facetSubgroupCarryReduction`.
The former gives a rational subgroup element $m$ and a position $w'$ such
that conjugation by $i(m)n$ carries the original split bounds at $v$ to
the changed chart bounds at $w'$, for every depth and absolute Lie vector.

The reduction keeps $m$ fixed. Write $\lambda$ for `LeviHeight.restrict`
in $C$. Applying `restrictedHeightStatement` to the identity restriction
of $C$ gives a rational direction $c$ that vanishes on all the roots of
the chart and satisfies
$$
c(\lambda(\chi)) =
  \operatorname{ord}(\chi(g)) + \operatorname{valuationHeight}(i(m)n,\chi)
  - (w'-v)(\lambda(\chi))
$$
for every rational character $\chi$. Thus $w=w'+c$ has the displacement
required by `Chart.CarriesTo.height`. Since $c$ vanishes on the roots,
`SubsystemMotion.splitBound_add_iff` preserves the bounds at $w'$, giving
`Chart.CarriesTo.bounds` for the same element $i(m)n$. The conclusion
requires no tameness or Galois stability of $w$.
