# Inserting one lattice into each period of a lattice chain

Let \(O\) be a discrete valuation ring with uniformizer \(\varpi\), let \(K\) be an
\(O\)-algebra field, and let \(L = (L_i)_{i\in\mathbb Z}\) be an \(O\)-lattice chain in a
\(K\)-vector space \(V\) of period \(e\), in the sense of Bushnell–Kutzko (1993), (1.1.1),
printed p. 20 (`bushnell-kutzko-1993-admissible-dual-gln`). This module adds one lattice
\(N\) with \(L_{i_0+1} \subsetneq N \subsetneq L_{i_0}\), for some \(0 \le i_0 < e\),
together with all its translates \(\varpi^q N\), \(q \in \mathbb Z\), where \(\varpi\) acts
through its image in \(K\). The lattices of the new chain form the set
\(L \cup \{\varpi^q N \mid q \in \mathbb Z\}\). In the setting of (1.1.1), \(K\) is the
fraction field of \(O\) and a chain is a linearly ordered set of lattices stable under
\(K^\times\). There every element of \(K^\times\) is a unit of \(O\) times a power of
\(\varpi\), so this set is \(L \cup K^\times N\). For a general \(O\)-algebra field \(K\)
the two sets can differ, and the module uses only the translates by powers of \(\varpi\).
The construction is internal to the Library. It yields a strictly finer lattice chain: its
period is \(e + 1\) and it contains every lattice of \(L\)
(`LatticeChain.exists_insertChain_lattice_eq`). Applied to that fact,
`LatticeChain.refinement_order_endFiltration_bounds` (module `LatticeRefinementBounds`) shows
that its endomorphism order is contained in that of \(L\). In the setting of (1.1.1)–(1.1.2), where
\(K\) is the fraction field of \(O\), this is the elementary step by which a hereditary order
is replaced by a strictly smaller one. Strictness of that inclusion of orders is not proved
here.

## Scaled submodules

`zpowSMulSubmodule c q X` is the inverse image of \(X\) under multiplication by \(c^{-q}\),
an \(O\)-submodule of \(V\) for every \(c \in K\) and every integer \(q\). For \(c \neq 0\)
multiplication by \(c^{-q}\) is inverse to multiplication by \(c^q\), so this submodule is
\(c^q X\); for \(c = 0\) and \(q \neq 0\) it is all of \(V\), whatever \(X\) is. It is monotone in
\(X\), equals \(X\) for \(q = 0\) (`zpowSMulSubmodule_zero`), and is strictly monotone when
\(c \neq 0\) (`zpowSMulSubmodule_lt`). For \(c\) the image of \(\varpi\), which is nonzero
by `LatticeChain.algebraMap_uniformizer_ne_zero` below, raising \(q\) by one multiplies by
the Jacobson radical of \(O\) (`zpowSMulSubmodule_add_one`). The translates \(\varpi^q N\)
above are `zpowSMulSubmodule` with \(c\) this image.

## Facts about one chain

- `LatticeChain.algebraMap_uniformizer_ne_zero`: the image of \(\varpi\) in \(K\) is nonzero.
  Otherwise \(L_e = \varpi L_0\) and \(L_{e+1} = \varpi L_1\) would both be zero,
  contradicting \(L_{e+1} \subsetneq L_e\).
- `LatticeChain.uniformizer_smul_mem_add_period_iff` and
  `LatticeChain.zpow_uniformizer_smul_mem_iff`: \(\varpi^k v \in L_{i+ke}\) if and only if
  \(v \in L_i\), for every integer \(k\).
- `LatticeChain.lattice_period_mul_add`: \(L_{eq+i} = \varpi^q L_i\).

## The refined chain

For \(q \in \mathbb Z\) and \(0 \le a \le e\), `LatticeChain.insertBlock` gives the lattice in
position \(a\) of the \(q\)-th period of the new chain:
\[
  M_{(e+1)q+a} =
  \begin{cases}
    L_{eq+a} & 0 \le a \le i_0,\\
    \varpi^q N & a = i_0 + 1,\\
    L_{eq+a-1} & i_0 + 1 < a \le e,
  \end{cases}
\]
and `LatticeChain.insertLattice` reads off \(M_j\) by dividing \(j\) by \(e+1\) with
remainder (`LatticeChain.insertLattice_eq`). Under the hypotheses
\(0 \le i_0 < e\) and \(L_{i_0+1} \subsetneq N \subsetneq L_{i_0}\), the definition
`LatticeChain.insertChain` packages \(M\) as an \(O\)-lattice chain:

- each \(M_j\) lies between two consecutive lattices of \(L\)
  (`LatticeChain.exists_lattice_le_insertBlock`), so it is a lattice
  (`LatticeChain.isLattice_insertLattice`);
- the inclusions \(M_{j+1} \subsetneq M_j\) are strict (`LatticeChain.insertLattice_succ_lt`):
  inside a period this is strictness for \(L\) or the hypotheses on \(N\) scaled by
  \(\varpi^q\), and across the end of a period it is
  \(M_{(e+1)(q+1)} = L_{e(q+1)} \subsetneq M_{(e+1)q+e}\);
- \(M_{j+e+1}\) is the Jacobson radical of \(O\) times \(M_j\)
  (`LatticeChain.insertLattice_add_period`).

The module then proves:

- `LatticeChain.period_insertChain`: the period of \(M\) is \(e + 1\);
- `LatticeChain.insertChain_lattice_zero`: \(M_0 = L_0\);
- `LatticeChain.exists_insertChain_lattice_eq`: every \(L_i\) is some \(M_j\); write
  \(i = eq + a\) with \(0 \le a < e\) and take \(j = (e+1)q + a\) if \(a \le i_0\) and
  \(j = (e+1)q + a + 1\) otherwise;
- `LatticeChain.insertChain_lattice_of_le`, `LatticeChain.insertChain_lattice_succ_self`
  and `LatticeChain.insertChain_lattice_succ_of_lt`: \(M_a = L_a\) for
  \(0 \le a \le i_0\), \(M_{i_0+1} = N\), and \(M_{a+1} = L_a\) for \(i_0 < a \le e\);
  the case \(a = e\) is \(M_{e+1} = M_{(e+1)\cdot 1 + 0} = L_e\).

## Endomorphisms of depth one

`LatticeChain.mapsTo_of_mem_insertChain_endFiltration`: if \(x \in \operatorname{End}_K(V)\)
satisfies \(x M_j \subseteq M_{j+1}\) for all \(j\) (membership in the depth-one step of
(1.1.2) for \(M\)), then

- \(x L_i \subseteq L_{i+1}\) for \(0 \le i < e\) with \(i \ne i_0\),
- \(x L_{i_0} \subseteq N\), and
- \(x N \subseteq L_{i_0+1}\).

The proof applies the hypothesis at \(j = i\) when \(i < i_0\), at \(j = i + 1\) when
\(i > i_0\), at \(j = i_0\) for the second claim and at \(j = i_0 + 1\) for the third, and
rewrites the lattices by the three position lemmas above. So on the layer
\(L_{i_0}/L_{i_0+1}\) such an \(x\) maps everything into \(N/L_{i_0+1}\) and kills
\(N/L_{i_0+1}\). Conversely, every \(x\) of depth one for \(L\) has depth one for \(M\), by
`LatticeChain.refinement_order_endFiltration_bounds` (module `LatticeRefinementBounds`)
applied to `LatticeChain.exists_insertChain_lattice_eq`.
