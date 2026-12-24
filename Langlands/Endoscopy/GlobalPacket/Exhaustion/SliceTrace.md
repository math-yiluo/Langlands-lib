# Continuous infinite-place tables on spaces of Hecke tests

`SliceTraceStatement` takes a discrete Hecke datum, normalized adelic Haar factors for `sliceUnits` and `slicePlaces` at a finite threshold, and one space $V_j$ of a `SliceFamily` above that threshold. For each index $k$ in an arbitrary type, prescribe a bounded continuous complex coefficient $φ_{k,i}$ on each infinite local group.

There exists a continuous complex-linear map from $V_j$ to the product of copies of $\mathbb C$ indexed by $k$. For every generator $b\in W_j$ and **every** `SeparatedTest` presentation of its test by infinite tests $u_i$ and the family's indicated finite factors, the map has values

$$b\longmapsto\left(\prod_{i\mid\infty}\int u_i(x)φ_{k,i}(x)\,d\mu_i(x)\right)_k,$$

where $\mu_i$ is the corresponding local Haar measure. The normalization scalar is part of the presentation. The result gives the same values for different such presentations.

This is an internal continuity step for the comparisons in Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8). Pairing the finite factors with normalized conjugate functions reduces the problem to integration of the full adelic test against bounded coefficients. The result concerns scalar coefficients. An application to operator traces also requires a representation of the local traces by such coefficients.
