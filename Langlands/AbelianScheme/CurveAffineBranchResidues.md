# Branch residues in an affine chart

Let $N\to X$ be a finite morphism over an algebraically closed field
$k$, let $U=\operatorname{Spec}(A)$ be an affine open of $X$ and let
$\operatorname{Spec}(B)$ be its inverse image. The points of the
geometric fibre over a $k$-point of $U$ correspond to the $k$-algebra
maps from $B$ to $k$ that extend its evaluation map on $A$.
`affineBranchEvaluation` is this identification on the actual rings
of sections. Distinct evaluations give distinct maximal ideals, so
the Chinese remainder theorem makes simultaneous evaluation onto
$k$ to the power of the number of branches surjective.

For a surjective finite morphism, the geometric fibre is nonempty.
If $B/\operatorname{im}(A)$ is finite-dimensional, the differences of
the branch residues give a quotient of dimension one less than the
number of branches. `affineBranchResidue_codimension` gives the
corresponding lower bound and characterizes equality by the image of
$A$ being the entire inverse image of the diagonal under evaluation.
The predicate `affineBranchDiagonal` expresses this image condition
for the rational point associated with a closed point of the chart.
In the normalization case this is an affine form of the inequality
between the delta invariant and the number of branches minus one,
whose equality case is studied in
[Stacks Project, Tag 0C1V](https://stacks.math.columbia.edu/tag/0C1V).
