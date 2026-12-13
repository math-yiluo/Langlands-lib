# Splitting the quadratic norm on units

Given a quadratic separable extension $P/K$ and a $K$-algebra map $e:P\to S$, the two maps from $P$ to $S$ obtained by precomposition with the two automorphisms give the product description of $P\otimes_K S$. The map `splitNormSection` takes a unit $x$ to the unit with coordinates $(x,1)$. Conjugation swaps coordinates, so the quadratic norm formula gives $x$. Applying a coefficient map to both coordinates proves naturality. This is the elementary split case needed to construct a cocharacter with prescribed multiplier.
