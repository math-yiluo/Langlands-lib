# Varying the places in the central projection

The coefficient comparison in Arthur, *A stable trace formula III*, §9,
pp. 131–132, uses the central-character test spaces of *A stable trace
formula I*, §3, (3.6), p. 40. This module derives a coverage result for
`CentralDatum.Level.space`. It supplies the hypothesis about lifts in
`givesProjectedExpansion_iff` of `ProjectedCoefficients` for these tests.
It makes no assertion about transfer or about the coefficients themselves.

## Statement

Let $G$ be affine and locally of finite type over a number field $F$.
Fix a `CentralDatum` $A$, including its closed central subgroup $Z$, and a
compact open subgroup $U$ of $G(\mathbb A_{F,f})$. For a finite set $V$
of places, `outsideLevel U V` is the inverse image of $U$ under the finite
projection from the subgroup of adelic points trivial at $V$.

Suppose that retaining only the coordinates in $V$ preserves $Z$ for
every $V$, and that the height domain is closed. For each norm-one test
$f$ and **every sufficiently large** $V$ under inclusion,
`eventually_adelic` gives a level $L$ with precisely these places and
outside subgroup, and a $g\in L.\mathrm{space}$ such that
\[
 A.\mathrm{project}(f) = (L.\mathrm{adelic}(g)).\mathrm{val}.
\]
In particular we can require that $V$ contain any prescribed finite set
$S$. `LevelTests A U S` consists of the levels with these conditions on
$V$ and the outside subgroup, paired with their local tests. `levelLift`
uses the chosen norm-one lift at each level. By `Level.project_lift` and
`CentralFibre.project_eq_iff`, the displayed equality identifies the
central projections of $f$ and of that lift on $G(\mathbb A_F)^1$. This
is `levelLift_coverage`. The lifts themselves need not agree with $f$.

For $Z$ equal to the image on adelic points of a morphism $J\to G$ with
$J$ connected reductive, `levelLift_coverage_of_map` discharges the two
extra hypotheses. Coordinate restriction preserves the image by
`ofPlaces_atPlaces_mem_map`. By `mem_domain_map` the height domain is the
preimage under the continuous character logarithm of the range of the
map on real character duals. The source dual is finite dimensional by
restriction to the split component and its split torus coordinates. The
range is therefore closed (`isClosed_domain_map`).

## Proof of coverage

1. For a compact set $C$ of adelic points, `coordinateHull C` allows an
   independent choice from its image at each place. Each regular function
   on $G$ is integral on those images outside some finite set of places.
   Indeed the open conditions of integrality outside a finite set form a
   directed cover of $C$. The compactness result
   `isCompact_setOf_forall_atPlace_mem` now applies to these compact local
   images.
2. On any compact set, the complement of a given open neighbourhood of
   the identity is covered by the conditions that a specified local
   coordinate differ from the identity. Take a finite subcover. Thus points
   trivial at all places in a sufficiently large $V$ must belong to the
   neighbourhood (`eventually_away_mem`). Apply this to the coordinate
   hull of $C\cup\{1\}$ to get the conclusion uniformly for the outside
   parts of points in $C$ (`eventually_awayPart_mem`).
3. Once $V$ contains all archimedean places, the outside level is open
   and compact by projection to the finite adeles and closedness of the
   outside subgroup. Apply step 2 to the compact image of $U$ in the
   adeles and a neighbourhood whose intersection with $Z$ maps into the
   open semicircle about $1$. All powers of each outside central element
   in the level remain there, so its character equals $1$.
4. Apply step 2 to the compact support of the test with neighbourhood the
   inverse image of $U$. This gives the support condition of `FitsLevel`.
   Apply the same step to the compact image of $U$ with neighbourhood
   given by the right level of an ambient Hecke lift of $f$. This gives
   right invariance, even when $U$ itself was chosen independently of
   $f$. The result follows from `exists_adelic_of_fitsLevel` in `LevelSlice`.
