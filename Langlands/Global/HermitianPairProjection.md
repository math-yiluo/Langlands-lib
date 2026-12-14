# Joint absolute continuity of the first two finite coordinates

For a normalized family of Hermitian frame measures in the second-kind
division case with unit coefficient, `IsNormalizedFrameFamily.absolutelyContinuous_pair`
shows that the image of each finite fiber under $(x,y,z)\mapsto(x,y)$ is
absolutely continuous with respect to product additive Haar measure.
`IsNormalizedFrameFamily.ae_isCoprime_pair_det` deduces that the determinants
of left multiplication by $x$ and $y$ generate the unit ideal of the
finite adeles almost everywhere. It applies `FiniteAdeles.ae_isCoprime_det`
to the two projection families with scalar directions $(1,0)$ and $(0,1)$.

The proof globalizes `IsNormalizedFrameFamily.ae_local_pair`. Fix a compact
open additive subgroup $U$ and intersect a countable clopen basis with $U$.
For each resulting set $T$, `planeCompensationSet` consists of $y\in U$
such that $L_y(U)$ contains every difference $D(x)-D(w)$ with $x,w\in T$.
Here $L_y$ is `finitePlaneLinear` and $D$ is `finiteDiagonalTuple`.
The condition for one difference is closed by projection along the compact
last coordinate. Thus the middle set is compact and the local theorem
applies on the corresponding rectangle whenever $T$ is nonempty.

By `ae_plane_section`, almost every frame in $U^3$ admits a continuous
linear right inverse $S$ of $L_y$. Choose a basis neighborhood of $x$ on
which $S(D(w)-D(x))$ belongs to $U$. Subtraction shows $y$ belongs to the
associated compensation set. Countability makes the local conclusions
simultaneous. Finally, a positive-measure preimage of a measurable Haar-null
set would contain a positive-measure compact subset. All three of its
coordinate projections fit into a single compact open subgroup by
`exists_compact_open_frame_subgroup`, contradicting the result on $U^3$.
