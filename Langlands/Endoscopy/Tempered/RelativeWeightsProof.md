# Comparing two gradings

`Langlands.Endoscopy.Tempered.relativeWeights` proves `RelativeWeightsStatement`.
Apply `Generic.sl2Weights` to the defining representation over $E$ and to
the adjoint representation on $L$ over $F$. For the latter the adjoint of
$x$ is nilpotent by restriction from the full matrix algebra. Write $A_j$
for the weight spaces on $L$.

An element of $A_j$ sends $W_i$ into $W_{i+j}$, since integer scalar
multiplication agrees over both fields. In particular $x$ raises by two.
To see that the filtration step $R_k$ on $L$ equals $\sum_{j\ge k}A_j$,
split an element of $R_k$ into its high and low weight parts at $k$.
The low part still lies in $R_k$. On each $W_i$ its image lies in the sum
of weights below $i+k$ and also in the sum of weights at least $i+k$.
Independence of the $W_j$ makes this image zero, and they span.

Cyclicity of the matrix trace implies that two homogeneous elements have
product of trace zero unless their weights sum to zero. This gives the
annihilation of $R_{1-k}$ by $R_k$. Conversely, the low part of any
annihilator still annihilates $R_{1-k}$, and by weight considerations it
annihilates all weights below $1-k$ as well. Separation forces it to vanish.
Finally for $k>0$ the raising map on adjoint weights sends $A_{i-2}$ onto
$A_i$ for every $i\ge k$. Taking sums proves the lifting assertion.
