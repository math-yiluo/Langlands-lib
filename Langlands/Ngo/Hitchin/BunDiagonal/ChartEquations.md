# Local section equations

A `ChartRing` consists of an algebra $A$ over a field $k$ and a finitely presented ring map $R\otimes_k A\to B$. For an algebra map $c:R\to C$, a `Point` is a map $B\to C\otimes_k A$ over $c\otimes 1$. `Point.change` changes the parameter algebra. These notions express the local form of taking sections on a product with an affine chart.

Choose a polynomial presentation with finitely many generators and relations. `Presentation.equations` starts with tentative generator images in $P\otimes_k A$. It evaluates a finite generating set of relations there and uses `finite_equations` to get a finitely generated ideal in $P$. Killing this ideal is equivalent to the specialized generator images coming from a point. The forward direction factors the specialized evaluation through the presentation map. The reverse direction compares the evaluation and the given point on coefficients and variables.

`agreement` cuts out the locus where two points become equal after specialization by applying the same tensor equation criterion to the differences on generators. Equality there suffices by surjectivity of the presentation map.
