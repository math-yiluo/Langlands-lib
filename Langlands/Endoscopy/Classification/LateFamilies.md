# Simultaneous tame constituents at one auxiliary place

`LateFamiliesStatement` concerns the local generic factors in Arthur,
*The Endoscopic Classification of Representations*, Proposition 7.2.1(iii)(a)
and its proof on pp. 398–399, and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(b)
and its proof on pp. 237–238. The rank bound and the condition on a pair
of parents are derived sufficient conditions for choosing these factors.

Let the parents be indexed by a finite type with positive ranks \(m_j\).
Suppose a `TameCocycle` of order \(n>\sum_j m_j\) is given. A `Late.Family`
lists actual irreducible bounded L-representations of prescribed parity,
trivial on the given wild subgroup and the Deligne factor, of total rank
\(m_j\) over each parent. A label records the rank and conjugacy class.
Isolation means that at least one occurrence over that parent has its
label only once in the entire family. The determinant is the product of
the constituent determinants on Weil elements.

For ordinary groups take \(\lfloor m_j/2\rfloor\) planes and one line
if \(m_j\) is odd. The orthogonal parents require sign \(+1\) and the
others require sign \(-1\) and even rank. Given `Late.Marks` and a
`Late.Projection` at a finite place, the family has distinct labels
within each parent, isolates the two specified parents (possibly equal),
and has precisely the pullbacks of `Marks.det` as determinants.
The projection hypothesis asks for a continuous surjective
homomorphism from the Weil group to the local multiplicative group,
mapping degree zero into units and the given wild subgroup into principal
units.

The bound permits distinct planes across all parents by `LatePlanesStatement`.
For rank one the prescribed marks distinguish the first parent by the
unramified quadratic character and a different second parent by a tame
ramified quadratic character. The latter choice departs from Arthur's
unramified line prescription (7.2.6) and uses the tameness allowed in
(iii)(a), as explained in `LateMarks`. In higher odd rank the construction
can use the trivial extra line. Repeated labels across other parents are
allowed.

For the unramified quadratic case take a quadratic character with the
even-degree kernel. On that subgroup the wild subgroup is taken by
preimage. `LateLinesStatement` supplies \(m_j\) lines per parent with any
prescribed square-one sign per parent, with all labels distinct across
the entire family. This strengthens the within-parent distinctness in
Mok's auxiliary choice.

The assertion concerns lists before the Arthur factors are attached.
It does not identify a Weil group with the quadratic kernel, construct
the reciprocity projection, or realize the lists by global cuspidal
representations or local packet tables.
