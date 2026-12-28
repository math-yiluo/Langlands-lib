# The comparison using pinned central shifts

For a selected induced datum the conclusion of `PinnedShifts.compare`
is the identity of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.4.4, p. 304, **conditional** on the data below.
The reduction uses the equisingular comparison of II.4.5, the logarithmic
restriction in II.4.6–7 and the passage to the limit in II.4.8. The
construction combines the diagram equation of I.1.10(5)–(6), pp. 13–14,
with the central torus map in II.4.7, p. 308.

## A single choice of central coordinates

`PinnedShifts` assumes the geometric field of `InducedClasses` is
algebraically closed and has a topology. The geometric field, the
local field and the Lie spaces for point integrals are in the same
universe. A pinning with central origin presents the geometric target.
The pinned source Levi maps into the geometric ambient group with its
specified twist. The central torus maps into the pinned source torus by
$k$ and its ambient centralizer is the Levi used to test equisingularity.

The two split tori in coordinates $C,C'$ and the matrix $D$ are used in
three places.

* The input `RestrictedCharacters` and the bound on its absolute root
  index set control logarithmic pullback for the lists $S,S'$.
* The diagram atlas uses the pinned Levi twist and the identity twist on
  the geometric target. Each diagram restricts on the center as in
  `PinnedDiagrams`. Its source point map intertwines the rational shifts
  with the pinned central points. Its target point map is the coordinate
  map at the central origin after geometric extension.
* The folded character map on the pinned tori restricts to `pullChar D`.
  The geometric part of the stable motion uses the points in $C'$. The
  pullbacks of the relative roots of the ambient central torus in $C$
  must occur in $S$.

The regular orbit presentations include their Haar measures, transport
at changed representatives, test preservation and class data. There is
one auxiliary lift per node. `MatchedSlices` supplies the ordinary charts
and the pointwise hypotheses at the original and auxiliary labels, with
central multiplication at auxiliary translates.

## Constructing the shift data

For a parameter $r$, `compatible` uses `central_point` on the source
and `Restriction.matches` in each diagram. On the target,
`CentralMotion.extend` transports the point to the geometric space.
Writing that point as a left translate of the central origin gives
multiplication by the required geometric point in coordinates. These
facts prove `DiagramAtlas.Compatible` for $r$ and `torusMap D r`.

`orbital` takes characteristic zero and a Hausdorff geometric topology.
It constructs `OrbitalShifts` using this compatibility. The prescribed
representatives have a matching semisimple parameter at each label.
The folding data, semisimplicity and continuity of regular coordinate
evaluations give the geometric shift relation by
`PinningClasses.PinnedLevi.geometricAction`. `MatchedSlices.slices`
provides the equisingular slices, with the same normalized chart at every
central translate of an auxiliary label.

## Scope of the distribution identity

`compare` uses `OrbitalShifts.compare_intervals` with these constructed
shifts. It assumes the scalar strongly regular identity on the induced
family, residue characteristic greater than five, the bounds of
`InducedRegular`, the stated topology on the Levi spaces and target
Levi group, and `LeviSeparationStatement` and
`TwistedRootRestrictionStatement`. It also requires the original and
auxiliary `IntervalChart` data, including the ordinary integral
normalizations and induced interval tests described in `IntervalCharts`.
For each stable distribution of finite orbital support, its transpose
transfer has finite orbital support and the endoscopic sum with the given
coefficients equals the ordinary evaluation on that transfer. Existence
of these pinned, matching and integral data for every datum of II.4.4
and the separate nonstandard input are outside this criterion.
