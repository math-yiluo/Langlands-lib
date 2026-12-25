# Proof of the exponential chart for isometries

`Langlands.Endoscopy.Tempered.isometryExponential` proves
`IsometryExponentialStatement`. The proof adapts the restriction argument of
`Langlands.Endoscopy.Tempered.SplitExponentialProof` to an arbitrary continuous
linear map $\sigma$ reversing multiplication and preserving $1$.

Put $\tau(z)=Q^{-1}\sigma(z)Q$. This map fixes $1$, is continuous and linear,
and reverses products. In particular $\tau(z^n)=\tau(z)^n$ by induction.
Where $z$ and $\tau(z)$ are both inside the convergence ball, applying
$\tau$ to the exponential series and using uniqueness of the sum gives
$\tau(\exp z)=\exp(\tau(z))$.

Use the embedding of units in the algebra to choose an open neighborhood of
$1$ on which the isometry equation tests membership in $G$ for units. Translate
this neighborhood by $-1$ and apply `exponentialChart` with the translated set
as the prescribed bound on the target. Restrict the resulting chart
$e(z)=\exp z-1$ to an open neighborhood of $0$ where $-z$ and $\tau(z)$ are in
the original chart source as well. The commuting exponential addition formula
makes $\exp(-z)$ the two-sided inverse of $\exp z$. Thus the isometry equation
for $\exp z$ is equivalent to $\exp(\tau(z))=\exp(-z)$. Injectivity in the
original chart turns this into $\tau(z)=-z$, precisely the subspace condition.

Finally lift the restricted chart through the embeddings $L\to A$ and
$G\to A$, the latter given by $g\mapsto g-1$. The equivalence just proved
identifies the two ranges on the chart. Inverses on the ranges give the
forward and inverse functions, and the embeddings give continuity in the
subspace topologies. The value at zero follows from $\exp(0)=1$.
