# The prism and the projection to strict flags

The contraction argument needs to move vertices in a way that may identify some of them. This module derives two chain calculations from the list boundary of `FlagBoundary` to handle that situation.

A weak flag of length $n$ is a list of that length in which each earlier vertex is related by $R$ to every later one. A strict flag also has no repetitions. For two vertex maps $f,g$, `move` denotes the induced map on chains and `prism f g` sends a generator on $[x_0,\ldots,x_{n-1}]$ to the alternating sum of the lists

$$
 [f x_0,\ldots,f x_i,g x_i,\ldots,g x_{n-1}],\qquad 0\le i<n,
$$

with sign $(-1)^i$ and the original coefficient. The prism on the empty list vanishes. The recursion in `prismTerms` separates the first summand and prefixes $f x_0$ to the negative of the prism on the tail. The cone identity gives `d_prism` by induction,

$$
 dP + Pd = g_* - f_* .
$$

Both maps must preserve $R$ for the support calculation. For the mixed part the proof also assumes $R(f x,g y)$ whenever $R(x,y)$, and $R(f x,g x)$ for each vertex. Then `On.prism` sends weak flags of length $n$ to weak flags of length $n+1$.

`regular` keeps a singleton if its list has no repetitions and sends it to zero otherwise. Suppose $R(x,y)$ implies $x\le y$ for a partial order. On weak flags this projection commutes with the boundary. Indeed, faces of a strict flag are strict. For an ordered list with repetitions, `degenerate_faces` uses induction if its tail has repetitions. Otherwise the head recurs in the tail and must equal the next entry by antisymmetry. The two deletions of these equal entries cancel and all other faces still have a repetition. This proves `On.d_regular` and allows a weak filling of a strict cycle to be projected to a strict filling.
