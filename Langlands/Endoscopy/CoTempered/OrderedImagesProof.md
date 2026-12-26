# Concentration and correction on every embedded irreducible

`orderedImages` proves `OrderedImagesStatement`. Suppose the label computations give degree $m$ and there is exact terminal data at degree $n$ for the same input. The signed Euler assignment gives a nonzero terminal quotient at $m$. If $n<m$, every term in degree $m$ vanishes. If $m<n$, every term in degree $m+1$ vanishes by the label computations, so the differential at $m$ is zero. Exactness below $n$ then makes every vector in degree $m$ a boundary. Either case contradicts nonvanishing.

Take a splitting on the old key from compatibility. An irreducible embedding projects nontrivially to some summand, since the inclusions and projections sum to the identity. The projection composed with the embedding is an isomorphism by irreducibility, so the input class equals that summand's label.

For each residual occurrence, identify the full groups by their equal catalog indices. The splitting transfers exact terminal data to every summand by `ExactTerminal.summand`. The occurrence correspondence identifies its transported label with one in the old row. The first part therefore puts every one of these label computations in the degree used for the entire induction. Apply `assigned_label` in that degree.

Postcompose the full terminal functor with the inverse of the center correction. This additive functor removes the same twist on all assigned images and on the full induction. The projection argument extends the image comparison to every irreducible embedding. The original label computations also supply `OrderedTerminal.Terms`.
