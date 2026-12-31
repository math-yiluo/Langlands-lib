# A full point fixer for the pointwise alcove fixer

For a regular position `c` of a transport `t`, the subgroup
`C.alcoveFixer t c` is the intersection of the full fixers over all
positions in the same alcove. The theorem
`Chart.Realizes.exists_fixer_eq_alcoveFixer` finds a position `v` in
this alcove at which the full fixer equals the intersection. The choice
of `v` matters. A symmetry of the alcove can fix a particular interior
point without fixing every point.

## Coinciding grids

The definition `gridTies R e v` is derived from `coordShift` in
`FacetFixerSteps`. It is the set of ordered pairs `(a,b)` in
`Option R × Option R` for which

\[
  e\bigl(\operatorname{coordShift}(v,a)-\operatorname{coordShift}(v,b)\bigr)
  \in \mathbb Z.
\]

Here `none` has shift zero, and the shift for `some a` is the value of
the root at `v`. For positive `e`, the condition says exactly that the
two translates of the grid \(e^{-1}\mathbb Z\) coincide.

The relation `Wild.Near R e v w` from `FacetWildNearby` says that each
coordinate difference at `v` lies in the closure of the grid cell of
the corresponding difference at `w`. A grid equality at `w` therefore
holds at `v`. This gives `Near.gridTies_subset`. If `v` has at most as
many ties as `w`, finiteness gives equality of the sets. When the
difference at `v` lies on the grid, the one at `w` then has the same
value. Otherwise both lie strictly on the same side of each grid level.
Thus `Near.reverse_of_ncard_le` gives the reverse relation as well.

## From a short segment to the entire alcove

`Transport.Regular.exists_min_gridTies` minimizes the number of ties
among the positions in the alcove. The image of the alcove under
`gridTies` is finite because there are finitely many coordinate pairs.

For the fixer comparison assume a chart `C` over a nonarchimedean local
field with finite residue field `k`, realizing `t` and normalized by
words. Assume `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N`. Use `Chart.Realizes.common_grid` to choose
positive `e` with `f.Gridded e` for the chart coordinates `f`.
Let `v` minimize the number of ties and take any `z` in the alcove.
Choose \(p=v+s(v-z)\) for sufficiently small positive rational \(s\).
The small segment lemma of `FacetAlcoveRigidity` keeps `p` in the
alcove. Applying `cutClosure_near` from `FacetNearbyProof` to the
finitely many affine coordinate differences gives `Wild.Near R e v p`.
Minimality gives `Wild.Near R e p v`.

By `Wild.fixes_original` from `FacetWildFixers`, every element fixing `v`
fixes `p`. This uses the reindexing of rational lattice depths and the
rational test for full fixation. Since `v` is in the open segment from
`p` to `z`, the relative index bound `Chart.Realizes.fixer_relIndex_bound`
of `FacetPointIndex`, with `Iwahori.fixerStepBound`, gives

\[
 [G_v\cap G_p:G_v\cap G_p\cap G_z]
 \le [L_v(0):L_v(0)\cap L_z(0)] = 1.
\]

Here \(G_x\) denotes `C.fixer x` and \(L_x(0)\) is `f.lattice x 0`.
The right side is one by `lattice_zero_le_of_sameAlcove` and the left
index is nonzero by `fixer_relIndex_ne_zero` and subgroup monotonicity.
Consequently every element fixing `v` fixes `z`. Intersecting over `z`
gives the desired inclusion. The opposite inclusion follows by choosing
`v` in the intersection that defines `C.alcoveFixer t c`.
