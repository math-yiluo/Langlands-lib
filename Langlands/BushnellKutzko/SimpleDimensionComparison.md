# Comparing the level-one lattices of two simple strata with the same element

This module proves the lattice form of Bushnell–Kutzko (1993), Proposition (5.1.2), printed
pp. 158–160. For a simple stratum \([\mathfrak A, n, 0, \beta]\) write \(\mathfrak h^1 = \mathfrak H \cap
\mathfrak P\) and \(\mathfrak J^1 = \mathfrak J \cap \mathfrak P\) (`simpleHLayer`, `simpleJLayer` at level
one), \(B\) for the centralizer of \(E = F[\beta]\) and \(\mathfrak Q = \mathfrak P \cap B\)
(`centralizerLattice L β 1`).

Both lattices contain a step of the radical filtration
(`exists_endFiltration_le_simpleLattices`), so their layers are full and finitely generated
(`isFullSubmodule_simpleHLayer`, `isFullSubmodule_simpleJLayer`, `fg_simpleHLayer`,
`fg_simpleJLayer`).

`simpleLayer_corestriction_exact` gives the level-one exact sequences of Bushnell–Kutzko (3.1.16)
used in the source. Fix a tame corestriction \(s\) for \(E/F\) and assume the chain is normalized
by \(E^\times\). Then the trace dual of \(\mathfrak h^1\) meets the kernel of \(s\) in
\(a_\beta(\mathfrak J^1)\), where \(a_\beta\) is the adjoint map. Next, \(s\) maps that dual onto
\(s(\mathfrak A)\). Last, \(\mathfrak J^1\) meets the kernel of \(a_\beta\) in \(\mathfrak Q\). The proof uses
the published descriptions of the dual (`simpleLayer_traceDual_adjoint`) and of the kernel of
\(s\) (`TameCorestriction.range_adjointMap_eq_ker`).

`map_tameCorestriction_order` identifies \(s(\mathfrak A)\) with the \(\mathfrak o_F\)-order \(\mathfrak A \cap
\mathrm{End}_E(V)\). `centralizer_indexRatio_corestriction` passes to the relative lattice chains
over \(E\) and applies `LatticeChain.indexRatio_order_radical` over \(E\). For two normalized chains
this gives \((s\mathfrak A_2 : s\mathfrak A_1) = (\mathfrak Q_1 : \mathfrak Q_2)\) and the commensurability of
the \(\mathfrak Q_i\).

`simpleLayer_indexRatio_identity` combines these for two simple strata \([\mathfrak A_i, n_i, 0,
\beta]\) with the same element. With trace duality for \(\mathfrak h^1_i\) and the abstract
`indexRatio_mul_eq_sq_of_exact`, it proves
\[
(\mathfrak J^1_1 : \mathfrak J^1_2)\,(\mathfrak h^1_1 : \mathfrak h^1_2) = (\mathfrak Q_1 : \mathfrak Q_2)^2 .
\]
The hypotheses include the scalar case \(E = F\).
