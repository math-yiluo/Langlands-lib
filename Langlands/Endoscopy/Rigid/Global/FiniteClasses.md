# Finite images of a class of the global rigid band

Kaletha, *Global rigid inner forms*, §3.5, p. 37, begins with an exact sequence
relating continuous cohomology of the inverse limit to the inverse limit
of the finite-level cohomology groups. `BandH2.finiteImages` is the map
from the middle term to the right-hand term.

At an index $i$, `LevelH2` is the quotient of continuous normalized
factor sets on the absolute Galois group by continuous coboundaries with
coefficients in $P_i(\bar F)$. Here the coefficient group is discrete.
For $i\le j$, composing a factor set with the transition $P_j\to P_i$
preserves the cocycle equation by equivariance. It carries a cochain
witnessing cohomology to such a cochain for the images. This gives
`LevelH2.down`, which respects composition. The same argument with the
continuous projections from $P$ gives `BandH2.finiteImage`.

`Tower.FiniteClasses` records the limit using adjacent compatibility
equalities on an exhaustive sequence. Compatibility of the projections
at every pair of comparable indices follows from `BandH2.down_finiteImage`.
The construction makes no assertion that these images determine a unique
global class.
