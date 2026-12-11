# A continuous lift through an injective map

Let \(E\) and \(F\) be complete, first-countable complex topological vector
spaces that are locally convex over \(\mathbb R\). Assume \(E\) is Hausdorff
and Baire. If \(j:F\to B\) is a continuous linear injection into a Hausdorff
space and \(A:E\to B\) is continuous and linear with \(A(E)\subseteq j(F)\),
`frechetClosedGraphLift` gives a continuous linear map \(L:E\to F\) with
\(jL=A\).

Injectivity makes the pointwise lift linear. Its graph is the closed
equalizer \(j(y)=A(x)\) in \(E\times F\). The graph inherits completeness
and local convexity. Projection to \(E\) is a continuous real-linear
surjection, so `frechetOpenMapping` makes it an open quotient map.
The lift composed with that projection is the continuous second projection,
which gives continuity of the lift itself.
