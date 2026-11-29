# Full integral submodules and uniform commensurability

An \(\mathfrak o_K\)-submodule \(P\) of a \(K\)-vector space is *full* (`IsFullSubmodule`) when every
vector has a nonzero integral multiple in \(P\). Full submodules are closed under enlargement
(`IsFullSubmodule.mono`) and finite intersection (`IsFullSubmodule.inf`).

`IsFullSubmodule.exists_pow_smul_le` shows that a power of the maximal ideal moves any finitely
generated submodule into a full one: clear the finitely many generators by one nonzero integer
and write it as a unit times a power of a uniformizer. `IsFullSubmodule.exists_pow_smul_le_inf`
then shows that two finitely generated full submodules \(P_1, P_2\) satisfy
\(\mathfrak p^N P_i \subseteq P_1 \cap P_2\) for a common \(N\).

For a lattice chain \(\mathcal L\), every step \(\mathfrak P^n\) of its endomorphism filtration is
full (`LatticeChain.isFullSubmodule_endFiltration`). The period identity shifts the filtration
under powers of the maximal ideal (`LatticeChain.pow_smul_endFiltration`). Clearing generators
of the order and using that shift puts a sufficiently deep step in any full integral submodule
(`LatticeChain.exists_endFiltration_le_of_isFull`). `relIndex_ne_zero_of_isFull` concludes that two
finitely generated full submodules of \(\mathrm{End}_K(V)\) are commensurable.

`LatticeChain.indexRatio_order_radical` applies the duality of the module `TraceDualIndex` to
two lattice chains. Since \(\mathfrak P_i^* = \mathfrak A_i\) by `traceLatticeDual_endFiltration`, it
gives \((\mathfrak A_2 : \mathfrak A_1) = (\mathfrak P_1 : \mathfrak P_2)\), together with the
commensurability of the radicals. Bushnell–Kutzko use this identity in the proof of (5.1.2),
printed p. 160.
