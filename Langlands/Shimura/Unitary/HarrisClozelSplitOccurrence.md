# Joint occurrence for commuting local actions

Consider a norm-preserving action $\pi$ of a group $A$ by bounded linear operators on a complex Hilbert space $E$, and two homomorphisms $\iota,\kappa:G\to A$ with commuting images. Let $G$ be a second countable, locally compact, totally disconnected Hausdorff group with a Haar measure. Assume that the $\iota$ action on $E$ has continuous orbits.

Let $\rho$ on $V$ be irreducible and admissible. Suppose there is a nonzero linear map from $V$ into $E$ intertwining the $\iota$ action. For each of $\iota$ and $\kappa$, suppose the images of all such intertwining maps separate bounded operators in the sense of `RestrictedTensor.OccurrencesSeparate`.

`exists_splitOccurrence` constructs a nonzero linear map from the external square of $\rho$ to $E$ intertwining the action of $(g_0,g_1)$ with $\pi(\iota(g_0)\kappa(g_1))$. This formulation uses identical copies of the local group, as in coordinates that identify the two factors over a split place by an involution.

## Origin and proof

The construction uses `RestrictedTensor.localOperator` and its action on occurrences. Choose a smooth functional $\psi$ and a vector $u$ with $\psi(u)=1$ by `exists_rankOne_of_ne_zero`. For each $v$, the map $x\mapsto\psi(x)v$ is a Hecke operator. Indeed, intersect a compact open subgroup fixing $\psi$ with an open subgroup fixing $v$ and apply `isHeckeOperator_of_isSmoothFiniteRank`.

`heckeColumn` sends $v$ to the corresponding bounded operator $B(v)$ on $E$. On an occurrence $J$ for $\iota$ it satisfies $B(v)J(x)=\psi(x)J(v)$. Separation proves linearity in $v$ and $B(\rho(g)v)=\pi(\iota(g))B(v)$. The operators commute with the second action by `localOperator_commute`.

Take $w$ with $J(w)\ne 0$. Evaluating at $J(u)$ shows $B(w)\ne 0$. Separation for the second action gives an occurrence $j$ for $\kappa$ and a vector $z$ with $B(w)j(z)\ne 0$. The bilinear map $(v,x)\mapsto B(v)j(x)$ now gives the desired linear map via `FiniteTensor.binaryLinearEquiv`. The proof checks equivariance on pure tensors and extends by linearity.
