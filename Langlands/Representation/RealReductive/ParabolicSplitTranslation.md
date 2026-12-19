# Translation of normalized induction at a unique pair of weights and characters

For a finite-dimensional irreducible Hilbert factor $F$ on a connected real
reductive group, `splitWeightFactor` is the module for the zero Levi on the
split weight space $F_\mu$ in the Harish-Chandra module of $F$.
`inducingTensorFiltration_layer` identifies the corresponding layer for the
inducing tensor with $\sigma_K\otimes F_\mu$, where $\sigma_K$ denotes the
Harish-Chandra module of the inducing representation. Its split parameter is
$\nu+\mu$ by `inducingTensorFiltration_parameter`.

`translation_normalizedInduction_of_uniqueSplitBlock` assumes inner type for
the group and the zero Levi, a parabolic center projection, and admissible
inducing representations $\sigma,\tau$. Suppose the zero Levi translation of
$\sigma_K$ with factor $F_\mu$ to character $\gamma$ is equivalent to $\tau_K$,
and $\tau_K$ has infinitesimal character $\gamma$. Let $\chi$ be the character
induced from $(\nu+\mu,\gamma)$. Among the pairs $(\xi,\delta)$ with a nonzero
generalized $\delta$-eigenspace on $\sigma_K\otimes F_\xi$, assume that only
$(\mu,\gamma)$ can induce $\chi$ at parameter $\nu+\xi$. Then translating the
normalized induction of $(\sigma,\nu)$ by $F$ to $\chi$ gives the Harish-Chandra
module of the normalized induction of $(\tau,\nu+\mu)$ up to equivalence.

This criterion follows from `ParabolicSplitBlock` and `ParabolicBlockComparison`.
The proof of `isolatedCoefficient_of_uniqueSplitBlock` uses admissibility and
finite dimensionality of each split weight space to get local finiteness of the
center on every tensor layer. The lifting theorem for the inducing tensor then
lets `isolatedCoefficient_of_uniqueBlock` isolate the indicated coefficient.
Finally `mem_inducedBlock` places the entire lower induction in the desired
block, so `translation_normalizedInduction_of_isolatedCoefficient` applies.
