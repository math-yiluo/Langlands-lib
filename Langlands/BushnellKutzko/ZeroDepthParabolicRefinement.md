# Refining a simple stratum of level zero at a noncuspidal layer

This module proves the geometric step of the noncuspidal case in the proof of Bushnell–Kutzko
(1993), (8.1.5), printed p. 269 (`bushnell-kutzko-1993-admissible-dual-gln`). In the source,
the order \(\mathfrak A\) is replaced by a strictly smaller hereditary order \(\mathfrak A'\),
normalized by \(E^\times\). Its intersection with \(B = \operatorname{End}_E(V)\) is an order
\(\mathfrak B'\), and the image of \(U^1(\mathfrak B')\) in \(U(\mathfrak B)/U^1(\mathfrak B)\)
is the unipotent radical of a proper parabolic subgroup. The stratum
\([\mathfrak A', n', 0, \beta]\) is again simple, with \(n'/e(\mathfrak A') = n/e(\mathfrak A)\).

## Statement

`exists_zeroDepth_parabolicRefinement` takes the following data:

- a simple stratum \(S = [\mathfrak A, n, 0, \beta]\) in \(V\) (the hypothesis `S.r = 0`);
- \(E = F[\beta]\), the subalgebra `elementAlgebra S.b` with the field structure given by
  simplicity;
- the \(\mathfrak o_E\)-lattice chain \(L_E\) = `S.chain.subfieldChain E _`;
- residue-field bases \(c\) of the layers of \(L_E\);
- a layer \(i_0\) and a block shape \(B\) of its rank whose standard parabolic over \(k_E\) is
  proper.

It produces a stratum \(T\) with:

- \(T\) simple, \(T.r = 0\) and `T.b = S.b`;
- the period of the chain of \(T\) strictly larger than that of \(S\);
- `T.n * e(S) = S.n * e(T)`, where \(e\) denotes the period;
- every lattice of \(S\) is a lattice of \(T\);
- \(U(\mathfrak A') \subseteq U(\mathfrak A)\) and \(U^1(\mathfrak A) \subseteq U^1(\mathfrak A')\);
- for every \(u \in U(\mathfrak B)\) (an element of `L_E.unitFiltration 0`) whose image under
  `LatticeChain.relativeUnitFiltrationEquiv` lies in \(U^1(\mathfrak A')\), the layer reduction
  `L_E.layerReduction c u` is the identity on every layer \(i \ne i_0\) and lies in
  `B.unipotentSubgroup` on the layer \(i_0\).

The Lean statement only asserts that the image of \(U^1(\mathfrak B')\) is contained in the
unipotent radical attached to \(B\). The construction uses the first block of \(B\), so this image
lies in the unipotent radical of the maximal parabolic of that block. That radical is contained in
the one attached to \(B\).

## Proof

1. A proper parabolic forces at least two blocks
   (`GeneralLinear.BlockShape.one_lt_length_of_parabolic_ne_top`).
   `LatticeChain.exists_refinement_layerReduction` (module `LayerFlagRefinement`) applied to
   \(L_E\) then gives an \(\mathfrak o_E\)-lattice chain \(M\) with:
   - \(e(M) = e(L_E) + 1\);
   - every lattice of \(L_E\) is a lattice of \(M\);
   - the layer property for elements \(u\) with \(u - 1\) of depth one for \(M\).
2. Lift \(M\) to an \(\mathfrak o_F\)-lattice chain with `PureApproximation.liftChain`. The lift
   is normalized by \(E^\times\) (`PureApproximation.liftChain_normalized`).
   `PureApproximation.exists_simple_of_normalized`, with \(\rho = 0\), gives a simple stratum
   \(T\) on this chain with:
   - \(T.r = 0\) and `T.b = S.b`;
   - `T.n * e(S) = S.n * e(T)`.

   The generator of \(E\) is `elementGenerator S.b`, by `subfieldEmbedding_elementGenerator` and
   `adjoin_elementGenerator`.
3. The lattices of the lift are those of \(M\), and the lattices of the lift of \(L_E\) are those
   of \(S\). So every lattice of \(S\) is a lattice of \(T\), and
   `LatticeChain.refinement_unitFiltration_bounds` gives the two unit-group inclusions.
4. Periods:
   - \(e(S)\) equals the period of the lift of \(L_E\)
     (`PureApproximation.period_eq_of_coe_lattice_eq`);
   - `PureApproximation.liftChain_period` multiplies periods by the ramification index
     \(e(E/F) > 0\);
   - hence \(e(S) = e(E/F)\, e(L_E) < e(E/F)\,(e(L_E) + 1) = e(T)\).
5. The image of \(u\) under `LatticeChain.relativeUnitFiltrationEquiv` is \(u\) viewed as an
   \(F\)-linear map. Depth one for the lift of \(M\) is depth one for \(M\), lattice by lattice, so
   the layer property of step 1 applies.
