# Restricting a maximal ray to one source block

In a source block of positive size $s$, let $P$ describe an initial segment of the ordered coordinates. `exists_inner_ray` constructs a shape and a lift whose projection has entries $\varpi^n$ on $P$ and $1$ elsewhere. Two indices lie in the same small block exactly when they have the same membership in $P$. The projected determinant is an $n$-th power, and the normalized Jacquet action admits `DiscInduction`.

If $P$ is empty or full, take a single block and `coverScalarPower` for $1$ or $\varpi$. This element is central in the full cover. Its unitary scalar action passes to the Jacquet module by `normalizedJacquet_ambientCenter_acts`, giving the vector induction principle in one step.

Otherwise, the least index outside $P$ determines a proper cut. Use `kpLeviPrefixUniformizerPower` for that maximal shape. Its projection follows from `projection_maximal_diagonal`. Irreducibility of the factor gives a monic annihilator on its Jacquet module by `kpLeviJacquet_exists_monic_aeval_eq_zero`, transported between roots and shapes. Together with the assumed closed disc bound this gives `HasUnitDiscSpectrum.discInduction`. In both constructions the determinant assertion follows by taking the determinant after projection of a power.
