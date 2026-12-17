# Representing a sheaf with an open subgroup action

`PresheafTorsor.OpenModel.globalModel` gives the representability step for torsor excision.
Let $G\to H$ over $S$ be an open immersion of group schemes with $H$ affine over $S$.
Let $F$ be a sheaf for the fppf topology on `Over S` with a natural left $G$-action
that is simply transitive on points in the sense of `PresheafTorsor.Action`. Assume
there is a section on a flat, surjective, locally finitely presented $V\to S$.
Then some scheme over $S$ represents $F$. The argument uses the affine cocycle model
from `Langlands.GroupScheme.CocycleTorsor` and the gluing of local representations.
It requires neither quasi-compactness of $G$ nor flatness of $H$ over $S$.

## The open image over an affine base

Suppose first that $S$ is affine and the chosen section $x$ is on an affine fppf
cover $U$. The differences of the two restrictions of $x$ form a $G$-cocycle.
Map it to $H$ and form the corresponding affine model. The composite

$$G\times_S U \longrightarrow H\times_S U \longrightarrow M$$

is flat and locally of finite presentation. The first arrow is open and the second
is the projection of the cocycle chart. `openImage` factors the composite as an
fppf cover of its open image $X$ followed by a monomorphism into $M$. In particular
the cover property here concerns the map onto $X$.

The section on $G\times_S U$ sends $(g,u)$ to $g\cdot x(u)$. In `affine`, the
point equality criterion `CocycleTorsor.mk_eq_mk_iff` compares two points in $M$.
Cancel the monomorphism $G\to H$ in the resulting group equation and use the
cocycle action identity and simple transitivity. This shows that equality in $X$
is equivalent to equality of the two sections. Every section on a test with a map
$u$ to $U$ has such a description, using its difference from $x(u)$.

## From the chart to a representation

`represent` isolates this argument for a general cover of $X$. Equality on the
fibres lets the sheaf section descend to $X$. To prove injectivity of evaluation,
lift two maps to the chart after two successive base changes of the cover and
cancel the resulting effective epimorphisms. For surjectivity, pull a given
section back over $U$, choose a chart point there, and descend its composite with
the map to $X$. The equality criterion supplies the required compatibility, and
separatedness identifies the resulting section with the original one.

For a general base, `restrict` transfers the action using the group point
comparison for base change. Over each affine chart of $S$, refine the pullback
of $V$ by `affineFppfRefinement` and restrict the given section. The preceding
construction now applies on each chart. `LocalRepresentation.exists_representation`
glues these local representations of the sheaf.
