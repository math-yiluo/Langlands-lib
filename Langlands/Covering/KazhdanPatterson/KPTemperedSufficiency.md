# From maximal Jacquet bounds to temperedness

`HasBoundedKPMaximalJacquetSpectra` tests the normalized Jacquet module of every maximal cut on the lift of the first-block uniformizer power. `tempered_of_maximal_unitDisc` assumes positive rank, admissibility and a unitary central character. It derives temperedness from these eigenvalue tests by adapting the compression and Cartan argument of `KPCasselmanSufficiency`.

Fix $\delta>0$ and put $t=1+\delta/2$. For a ray write $q$ for the norm of the inverse half modulus. By `one_lt_norm_maximal_inverseHalfModulus`, $q>1$. A nonzero compression eigenvalue $b$ gives a nonzero Jacquet vector by `jacquet_mk_ne_zero_of_compression_eigenvector`. Normalization multiplies its eigenvalue in absolute value by $q$, so $q|b|\le 1$. Thus every compression eigenvalue, including zero, has norm strictly below $q^{-1/t}$.

Use a common compact open subgroup with the contraction properties for every block shape, small enough to fix the vector and functional. The singleton shape supplies the factorization and weak contractions on the entire dominant lattice. Admissibility allows `compressedLatticeCoefficientBound` to produce rates $0<a_i<q_i^{-1/t}$. The compact translates and finite correction set are included by `compactTranslateLatticeBound`.

On the volume side, the Iwahori decomposition and centrality in the Levi bound each double coset index by $w_i=q_i^2$. The lattice volume lemma `latticeCentralQuotientVolume` combines the bounds for any quotient Haar measure. Since $a_i^2 w_i^{1/t}<1$, `cartanLatticeMemLp` yields the required $L^{2+\delta}$ estimate. In rank one the set of maximal cuts is empty and the same finite lattice argument applies.
