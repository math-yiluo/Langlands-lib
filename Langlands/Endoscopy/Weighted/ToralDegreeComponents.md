# Degree-zero characters and components of the fixed dual torus

For an action $m$ on a based datum, let $C$ be the cocharacter
coinvariants. `fixedComponent` takes a fixed point of the complex dual
torus to its component for the topology of pointwise evaluation. It first
uses `mem_fixed_iff` to identify the two descriptions of fixedness, then
takes the quotient by the connected component of the identity. This map
is surjective because the quotient map is.

`LocalDuality.componentDuality` for the cocharacter representation gives
finiteness of this group of components and identifies it with the complex
characters of the torsion of $C$. Substituting any equal submodule $P$
gives `dualityOn`. On the component of a fixed dual point $\kappa$, its
value at $x\in P$ is the value at $x$ of the character of $C$ descending
from $\kappa$. This follows from the evaluation formula for torsion
restriction. Since every $x$ lifts to a geometric cocharacter, two
components agree exactly when their representatives have equal values on
all cocharacters projecting into $P$ (`fixedComponent_eq_iff`).

In particular `ker_degree` permits $P=\ker(\deg)$ and yields
`degreeDuality`. For $y$ of degree zero the resulting character takes
$[y]$ to $\kappa(y)$. This is a consequence of integral monodromy degree
and complex component duality.
