# Finite tests for quadratic tangent conditions

For a subset $s$ of a real vector space, `QuadraticTangent s x v` requires the linearization at $x$ of every equation $B(y,y)+l(y)+c=0$ on $s$ to vanish on $v$. Here $B$ is bilinear and $l$ linear. The condition makes sense even when $x$ is outside $s$.

`QuadraticTangentStatement` gives one polynomial map to a finite real coordinate space vanishing on $s$ whose differential kernel at every point is exactly this space of variations. The construction comes from finite dimensionality of the space of coefficient triples. It allows conditions such as bracket preservation to be imposed simultaneously for all pairs of Lie algebra vectors.
