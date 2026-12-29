# Translating comparisons of leading terms

The definitions in `FacetMotionDirections` come from the filtration formula in
`Chart.splitBound` and the comparison required by `NormalizerPairedMotionStatement`.
They apply to entire weight spaces. In particular, an action may mix several
absolute root lines whose weights agree on a direction.

For a rational linear form $x$ on the character lattice and a rational number
$q$, `weightSlice x q` keeps precisely the root coordinates with
$x(α)=q$. It keeps the toral summand exactly when $q=0$. These projections
together separate vectors. The corresponding operator on geometric Lie
vectors via `Chart.expand` is `Chart.directionProjection`.

`Chart.MovesDirection g x y` requires equality of $x$ and $y$ on the restrictions
of rational characters and intertwining of the projections for $x$ and $y$
by the geometric adjoint operator of $g$. The filtration bound at $v+x$ and
depth $d$ is equivalent to the family of bounds at $v$ and depth $d-q$ for
the projected vectors. On a retained root this is the identity

$$d-(v+x)(α)=(d-q)-v(α).$$

Consequently `Carries.translate` takes a move from $v$ to $w$ to the move
from $v+x$ to $w+y$. The equality on characters cancels the additional
terms in the height equation.

For a chart realizing a transport, assume the value of $x$ on each root is
unchanged by the transported index permutations. `exists_directionProjection`
uses `Chart.smul_expand` to see that projection preserves Galois fixed
vectors. On the toral component the Galois formula fixes zero, and on each
root the line multiplier is unchanged when the line is retained. Descent
of Lie-kernel vectors gives a rational vector realizing the projection.
`Coordinates.spec` identifies its tame coordinates. On the retained
coordinates `GradedField.reduce_congr` identifies the two reductions at
equal depths, and every other coordinate reduces to zero.

`Coordinates.MatchesMotion` compares leading terms at one pair of positions
and all rational depths across two fields. Its translation lemma assumes
both elements carry the given pair, both move $x$ to $y$, and the root values
of $x$ are stable as above. For each $q$ it applies the original comparison
at depth $d-q$ to projected rational inputs. The action on directions
identifies their translates with projections of the outputs. The resulting
identities for all $q$ give the full equality of leading terms. No
surjectivity of leading terms is required.
