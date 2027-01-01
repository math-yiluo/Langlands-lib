# Principal adeles as rational sections on the geometric curve

Let $X$ be smooth of relative dimension one and separated over a finite
field $k$. Given a cyclic ordering `BranchChoice` at every closed point,
`branchPoint` identifies the pairs $(x,i)$ of a place and a cyclic index
with closed points of $Y=X_{\bar k}$. It uses `branchEnumeration` with
the ordering of residue embeddings in `orderedEmbeddings`.

Assume that $Y$ is integral with noetherian underlying space. Fix coordinates
at the places of $X$, a commutative group scheme $H$ over $X$, and
`OrbitCoordinates` for the given indexed orbit data. Write $H_Y$ for the
pullback of $H$ to $Y$. Use the coordinate system `geometricCoordinates`
on $Y$ and fix an isomorphism $f^*H_Y\simeq K$, where $f$ projects the
family on the test algebra $\bar k$ over itself to $Y$.

For any branch $b=(x,i)$ and its corresponding point $y$, `sectionAt` is
the multiplicative equivalence from the local centralizer group at $x$ to
sections of $K$ on the puncture at $y$. It composes the point coordinates
with `branchSections`. By `sectionAt_integral`, extension across $y$ is
equivalent to integrality of the loop in those point coordinates. This
uses the disc model at the particular place, including exceptional places.

Suppose $H$ is affine over $X$ and $H_Y$ smooth over $Y$.
`principalEquiv` identifies the principal subgroup in the restricted
product of the cyclic centralizer groups with the group of rational
sections of $K$ on the family. Indeed, two rational sections of $H_Y$
with identical adeles give the same section at every geometric puncture
by `branchSections_rational` and surjectivity of `branchPoint`. Injectivity
of the diagonal on the closed point diagram and the equivalence
`liftRational` then give equality of the original sections. This identifies
the range of the adelic map with its domain. Pull that identification back
through the adelic coordinates and compose with `liftRational`.

`principalEquiv_apply` computes the resulting section at $y$. Its
restriction there equals `sectionAt` of the $(x,i)$ entry of the principal
tuple. To prove this, evaluate the equality defining the recovered rational
section at $x$, use `chart_atPlace` to read the $i$-th entry and apply the
rational restriction formula once more.
