# Refining a lattice chain along the first block of a layer

In the noncuspidal case of the proof of Bushnell–Kutzko (1993), (8.1.5), printed p. 269
(`bushnell-kutzko-1993-admissible-dual-gln`), a proper parabolic subgroup \(\mathcal P\) of the
reductive quotient \(U(\mathfrak B)/U^1(\mathfrak B) = \prod_i GL(m_i, k_E)\) is realized as the
image of \(U(\mathfrak B')\) for a smaller hereditary order \(\mathfrak B' \subset \mathfrak B\),
and its unipotent radical as the image of \(U^1(\mathfrak B')\). That is a statement in the
setting of BK93, where the field is the fraction field of the discrete valuation ring.

This module proves the containment used later, for one layer and with the first block of the
given block shape. It works for a lattice chain \(L\) over a discrete valuation ring \(O\), with
residue field \(k\), in a vector space over an \(O\)-algebra field \(K\). The inserted lattice is
the preimage in \(L_{i_0}\) of the span of the first \(k_1\) basis vectors of the layer
\(L_{i_0}/L_{i_0+1}\), where \(k_1\) is the size of the first block. Let \(g \in U(\mathfrak A(L))\)
with \(g - 1\) of depth one for the refined chain. On the layer \(i_0\), the reduction of \(g\)
minus the identity vanishes at every entry \((r, s)\) except those with the row \(r\) in the first
block and the column \(s\) in its complement. So the reduction lies in the unipotent radical of the
maximal parabolic of type \((k_1, m_{i_0} - k_1)\), where \(m_{i_0}\) is the dimension of the
layer, and this radical is contained in the unipotent
radical of the parabolic of the given block shape. The theorem asserts only this containment. It
does not identify the image of the unit group of the refined chain with the maximal parabolic;
that identification belongs to the BK93 setting and is not used here.

## Block shapes

For a block shape `B` of rank \(n\) (`GeneralLinear.BlockShape`):

- `GeneralLinear.BlockShape.index_val_lt_size_zero_iff`: a standard coordinate
  `B.index i a` is smaller than the size of the first block exactly when `i` is the first block.
  The proof uses `finSigmaFinEquiv_apply`: the coordinate is the sum of the sizes of the
  earlier blocks plus `a`.
- `GeneralLinear.BlockShape.one_lt_length_of_parabolic_ne_top`: if the standard parabolic
  `B.parabolic R` is proper, then `B` has at least two blocks, since with at most one block the
  defining condition of `GeneralLinear.BlockShape.mem_parabolic_iff` is vacuous.
- `GeneralLinear.BlockShape.size_zero_lt`: with at least two blocks the first block has size
  smaller than \(n\).
- `GeneralLinear.BlockShape.mem_unipotentSubgroup_of_head`: if a matrix \(g\) differs from the
  identity only at entries \((r, s)\) with \(r\) in the first block and \(s\) outside it, then
  \(g\) lies in `B.unipotentSubgroup R`. This is checked with
  `GeneralLinear.BlockShape.mem_unipotentSubgroup_iff`, which asks for two things. First,
  every entry below the block diagonal is zero. Such an entry has its row in a block after
  the first, so its row lies outside the first block and the entry agrees with the identity,
  which is zero there. Second, every entry inside a diagonal block agrees with the identity.
  Here the row and the column lie in the same block, so they are both in the first block or
  both outside it, and the support condition again forces agreement with the identity.

## The intermediate lattice

For a submodule \(W\) of the layer \(L_i/L_{i+1}\), `LatticeChain.layerPreimage i W` is its
preimage in \(L_i\) (`LatticeChain.mem_layerPreimage`). It lies between \(L_{i+1}\) and \(L_i\),
strictly above \(L_{i+1}\) when \(W \ne 0\) (`LatticeChain.lattice_succ_lt_layerPreimage`), and
strictly below \(L_i\) when \(W\) is proper (`LatticeChain.layerPreimage_lt`).

For a residue-field basis \(c\) of a layer, `LatticeChain.headSpan c m` is the span of the
\(c_r\) with \(r < m\). Coordinates of its elements vanish at indices \(r \ge m\)
(`LatticeChain.repr_eq_zero_of_mem_headSpan`). It is nonzero when \(0 < m\) and the layer has
positive dimension (`LatticeChain.headSpan_ne_bot`), and proper when \(m\) is less than the
dimension (`LatticeChain.headSpan_ne_top`).

## Layer reductions

`LatticeChain.layerReduction c g i` is the matrix, in the basis \(c_i\), of the action of
\(g \in U(\mathfrak A(L))\) on the \(i\)-th layer.

- `LatticeChain.layerReduction_sub_one_apply`: if \(v \in L_i\) lifts the basis vector
  \(c_{i,s}\), then the \((r, s)\)-entry of this matrix minus the identity is the \(r\)-th
  coordinate of the class of \((g-1)v\). This follows from `LatticeChain.layerReduction_spec`
  and `Matrix.GeneralLinearGroup.toLin'_apply`.
- `LatticeChain.layerReduction_eq_one`: if \((g-1)L_i \subseteq L_{i+1}\), then the reduction
  on the \(i\)-th layer is the identity, since all these classes vanish.
- `LatticeChain.layerReduction_mem_unipotentSubgroup`: let \(P\) be the preimage of the span of
  the first \(k_1\) basis vectors of the \(i\)-th layer, where \(k_1\) is the size of the first
  block of \(B\). If \((g-1)L_i \subseteq P\) and \((g-1)P \subseteq L_{i+1}\), then the
  reduction lies in `B.unipotentSubgroup`. The class of \((g-1)v\) lies in the span of the first
  \(k_1\) basis vectors, so a nonzero entry has row \(r < k_1\). For \(s < k_1\) the lift \(v\)
  lies in \(P\), so the class of \((g-1)v\) vanishes. Hence a nonzero entry also has column
  \(s \ge k_1\), and `GeneralLinear.BlockShape.mem_unipotentSubgroup_of_head` applies.

## The refinement

`LatticeChain.exists_refinement_layerReduction` (for \(O\) a discrete valuation ring and \(K\)
an \(O\)-algebra field) takes bases \(c\) of the layers, a layer \(i_0\) and a block shape \(B\)
of its rank with at least two blocks. It produces an \(O\)-lattice chain \(M\) with the
following properties:

- the period of \(M\) is one more than that of \(L\), and \(M_0 = L_0\);
- every lattice of \(L\) is a lattice of \(M\);
- for every \(g \in U(\mathfrak A(L))\) with \(g - 1\) of depth one for \(M\), the reduction of
  \(g\) is the identity on every layer \(i \ne i_0\), and on the layer \(i_0\) it lies in
  `B.unipotentSubgroup`.

The chain \(M\) is `LatticeChain.insertChain` (module `LatticeChainPeriodInsertion`) with the
intermediate lattice \(N = P\) built from the first block of \(B\). The required strict
inclusions \(L_{i_0+1} \subsetneq P \subsetneq L_{i_0}\) hold because \(0 < k_1 < m_{i_0}\).
The three layer conditions come from `LatticeChain.mapsTo_of_mem_insertChain_endFiltration`.

`LatticeChain.exists_refinement_layerReduction_of_parabolic_ne_top` states the same with the
hypothesis that the standard parabolic of \(B\) over \(k\) is proper, which implies that \(B\)
has at least two blocks (`GeneralLinear.BlockShape.one_lt_length_of_parabolic_ne_top`).
