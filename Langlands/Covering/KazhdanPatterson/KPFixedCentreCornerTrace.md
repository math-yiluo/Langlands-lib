# The trace factor of a local Hecke corner

`kpCornerOperator` integrates the underlying test of a compact open Hecke corner against an isometric representation restricted along a group homomorphism $j$. The restricted orbits are assumed continuous.

Suppose the equivariant maps from a smooth local representation $\rho$ into the Hilbert space determine bounded operators there (`OccurrencesSeparate`). Then `kpCornerOperator_level` gives an `IsKPLevelAction` relative to the action of the corner on $\rho^K$. The proof uses `heckeOperator_occurrence` to check linearity and multiplication on the image of each such map. For the kernel condition, first apply the normalized indicator of $K$. Its image is fixed by $K$, and convolution on the right by this indicator leaves the corner test unchanged. Thus a test annihilating the fixed vectors acts as zero on each occurrence.

For an irreducible admissible $\rho$ on a locally compact Hausdorff totally disconnected group, `kpCornerOperator_trace` gives
\[
 \operatorname{Tr}(L(a)T)=\Theta_\rho(a)\,\mathrm{kpLevelWeight}(\rho^K,T).
\]
Here $L$ denotes `kpCornerOperator`, $T$ is trace class, commutes with every $L(a)$, and satisfies $L(1)T=T$. The formula follows from `IsKPLevelAction.trace` using `RestrictedTensor.exists_cornerAction_eq` for surjectivity and `Character.distribution_cornerTestFunction` for the trace on fixed vectors. It applies also when $\rho^K$ vanishes.
