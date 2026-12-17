# Finite étale frames on a normal base

`Monodromy.normal` proves the final clause of `MonodromyStatement`. The base
$X$ is connected and locally noetherian, and each stalk is an integrally
closed domain. Given a right torsor $P$ for a discrete group $D$, the proof
constructs a subsheaf of frames with finite locally constant fibres. This
suffices even when $D$ is infinite.

## Charts and transition values

The domain condition on the stalks gives irreducibility of $X$ by
`irreducibleSpace_of_isDomain_stalk`. A `Chart` is an irreducible étale
scheme over $X$ with a chosen section of $P$ and quasi-compact self-overlap.
The refinement in `Chart.exists_through` adapts the affine refinement of
`EtaleLocalSystem.nonempty_iso_constant_of_level_of_irreducible` in
`Langlands.AlgebraicGeometry.EtaleLocalSystemDescent`. Start with a lift of a
base point in a trivializing cover. Normality makes its connected component
irreducible and open. Choose an affine neighbourhood inside that component
mapping into an affine open of $X$. The self-overlap can be computed over the
affine open, so it is affine and quasi-compact. This gives a chart through
each point of $X$.

For charts $A,B$ with chosen frames $a,b$, let $R(A,B)$ be the range of the
coordinate $[a,b]$ on $A\times_X B$, with the frames pulled back along the
two projections. The images of the charts in $X$ are nonempty open sets and
intersect, so $R(A,B)$ is nonempty. The key observation of `range_mul` is
$$
 R(A,B)R(B,C)\subseteq R(A,C).
$$
Indeed, the fibres of two specified values on the respective overlaps are
nonempty open sets. Their projections to $B$ are open by étaleness and meet
by irreducibility of $B$. A pair of points mapping to the same point of $B$
lifts to the fibre product of the overlaps over $B$. The two pulled-back
middle frames coincide there, so the coordinate product law realizes the
product of the two values. Now fix $d\in R(B,A)$. Left multiplication by
$d$ injects $R(A,B)$ into $R(B,B)$, which is finite by quasi-compactness and
local constancy. This proves `range_finite`.

## A representable subsheaf of frames

Fix a reference chart $C$. A section $p$ over $T$ belongs to `finiteFrames`
if for every $S\to T$ and every chart map $S\to A$ its coordinate relative
to the frame of $A$ takes values in $R(A,C)$. This defines a subfunctor. To
check membership locally, pull a covering sieve of $T$ back to $S$ and lift
each point of $S$ along an arrow in that sieve. Coordinates commute with
restriction, so the condition holds at the original point as well. This gives
the sheaf property. The reference frame itself belongs to this subsheaf.

When a map $T\to A$ is given, `mem_iff` reduces all the tests to the single
coordinate on $T$ in chart $A$. Indeed, changing to chart $B$ multiplies
that coordinate on the left by an element of $R(B,A)$. The inclusion above
keeps it in $R(B,C)$. Thus over $A$ the sheaf is the sheaf of continuous
maps into the finite discrete set $R(A,C)$. `model` constructs the inverse by
acting on the frame of $A$, and `localIso` proves naturality.

To keep the group and scheme universes independent, choose a covering family
of charts indexed by the points of $X$. Sections inject into families of
coordinate functions on the pullbacks to these charts by sheaf separatedness
(`small`). Each range is small, so the sheaf values and finite local models
can be replaced by equivalent types in the scheme universe. The equivalence
preserves the sheaf condition.

`frameCover` applies `finiteLocallyConstantRepresentable` to this sheaf.
The identity of the representing finite étale scheme $Y$ supplies a section
of $P$ over $Y$. The reference frame supplies a map $C\to Y$, proving that
$Y$ is nonempty. Lift the geometric point to $Y$ and use `section_monodromy`
to obtain monodromy for the resulting frame. Every other geometric frame is
its right translate by a constant group element, so `HasMonodromy.translate`
gives the required conjugated homomorphism.
