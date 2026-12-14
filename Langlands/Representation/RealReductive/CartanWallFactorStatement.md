# The Cartan action at a single wall

`Langlands.RealReductive.CartanWallFactorStatement R` concerns a root frame $B$ of a θ-stable Cartan. For each nonzero root label at index $i$, it gives a `RootTriple` with $E=B_i$, an opposite root vector $F$, and a zero-root vector $H$ satisfying the $\mathfrak{sl}_2$ relations. Every complex Cartan vector acts on $E,F$ with opposite scalars.

Let $f,d$ be real linear functionals on the labels. Assume $d$ vanishes at the chosen label and each index positive for $f$ is either $i$ or positive for $d$. Suppose a complex-linear bracket endomorphism $T$ fixes the complex Cartan modulo strictly $f$-positive weights. Write $c(H)$ for coordinate $i$ of $TH-H$ and set $s=-c(H)/2$, called `RootTriple.parameter`. Then for every complex Cartan vector $Y$ satisfying $[Y,E]=aE$,

$$TY \equiv Y-saE \pmod{\text{strictly }d\text{-positive weights}}.$$

This internal consequence of Cartan commutativity isolates the parameter of the root translation when moving from a chamber to its wall. The normalization uses $[H,E]=2E$.
