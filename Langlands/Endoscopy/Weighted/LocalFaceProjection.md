# The real height of a face Levi

The local weight of Halleck-Dubé §16.1 uses projections of chamber heights.
This module identifies the projection to the larger fixed center with the
height of the parabolic face chart itself. It assumes an invariant metric
and uses the same character lattice for the two Levi groups.

Let $W$ be a `LocalLevi.FaceChart` attached to a cocharacter $\nu$ with
zero set $T$ containing the original Levi roots $S$. `FaceChart.Coordinates`
records a Galois pinning of its Levi $L$, coordinates indexed by $T$,
and compatibility of the torus restriction with the original Levi
embedding $M\to L$. Under `LeviDirections` for $S$, `nonempty_coordinates`
constructs this data. Transport $\nu$ along the given isomorphism of tori,
then identify the root datum of its centralizer with the orthogonal root
pairing on the ambient torus. The root values agree by `root_direction`.
As in `LocalModelLevi`, a regular invariant direction selects a pinning.
The two torus maps into $L$ agree after composition into the ambient group,
so closedness gives their equality and hence the character comparison.

Given such coordinates, `Coordinates.height` uses the rational-character
bijection of `leviHeightStatement` for $L$. For a chart $P$ refining $W$,
`Coordinates.project_height` proves

$$\operatorname{pr}_{\mathfrak a_L} H_P(g)=H_W(g).$$

Indeed `LeviHeight.eval_projection` preserves the evaluations on all
rational characters of $L$, and `FaceChart.height_restrict` computes those
evaluations in the smaller Levi. Injectivity gives equality. Applying this
identity to two refinements and using vanishing on a chart's own radical
gives `orthogonal_of_radical`. Thus for any $n$ in the radical of a second
refinement $Q$, $H_P(n)$ is perpendicular to the whole fixed center of $L$.
