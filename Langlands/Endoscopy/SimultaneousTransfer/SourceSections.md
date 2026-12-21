# Regular sections for lifting prescribed constant terms

`LocalFamily.Grading.SourcePatches` gives three ways of handling a local
parameter in the lifting argument for the source filtration. The first two
are [local vanishing and descent at the centralizer](SourceNeighborhood.md).
The third uses a finite number of families of regular points. It is a
sufficient condition derived from the local lifting problem in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.2
(2)–(4), pp. 77–79. The constant term identity on common regular rows
uses I.3.1, pp. 56–57.

Fix a proper representative and a parameter. Each `Track` gives common
regular points varying in the chosen Levi or in a Levi on which the
required constant term is zero. `Track.row` records this distinction in
`SourceIndex`. The [full orbit family](FullTrack.md) on that Levi has
fixed full centralizer measures near the parameter, a proper orbit map
with the parameter retained and the indicated determinant conditions.
`Sections` requires the tracks to cover the relevant rows nearby up to
ambient rational conjugacy. `Covariant` requires the prescribed values
on these orbits to transform by the inverse character.

For `Sections.lift`, [finite interpolation](FiniteRows.md) first gives a
single ambient orbital class with the prescribed values at the centers of
all tracks. Take its constant term on each Levi and subtract the desired
class there. The resulting evaluation vanishes at the center. In
`SourceSpace.zero_near`, passage from the neutral to the full quotient
multiplies this evaluation by the inverse component index. The full
integral stays zero nearby. The index is positive at each point, so the
neutral evaluation also vanishes nearby. This argument permits the index
to vary. `Track.agree` applies the common regular constant term identity
to recover the desired equality. Finiteness gives one neighborhood for
all tracks. Covariance on both sides then gives equality on every row
over that neighborhood.

`germs_of_patches` combines the three cases under the row laws and ambient
coherence. It assumes a locally compact parameter space and does not
construct the geometric families or the centralizer descent data.
