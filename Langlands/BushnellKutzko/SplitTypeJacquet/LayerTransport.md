# Standard coordinates for a lattice chain with cuspidal layer data

Module `Langlands.BushnellKutzko.SplitTypeJacquet.LayerTransport`. Let `F` be a nonarchimedean
local field, `V` an `F`-vector space with `Module.finrank F V = m + 1` (hypothesis `hV`), `L` an
`𝒪[F]`-lattice chain in `V` and `a` cuspidal layer data for `L`. The adapted basis is formed
with the chosen uniformizer `unif F`.

- `layerRank_posV`, `layerRank_sumV`: the layer ranks are positive and their sum is `m + 1`
  (the adapted basis of `LayerBasis` has `m + 1` elements by `hV`).
- `layerShapeV hV a`: the block shape whose blocks are the layer ranks in reversed order.
  `layerEquivV hV a : Fin (m + 1) ≃ Σ i, Fin (a.rank i)` numbers the adapted basis by the standard
  coordinates; `layerEquiv_fstV`, `layerEquiv_symm_applyV`, and `layerEquiv_lt_iffV` (the layer
  order is opposite to the block function `blkOf (layerShapeV hV a)`).
- `factorEquivV`, `layerDatumV hV a`: the finite cuspidal datum over `𝓀[F]` whose `i`-th label is
  the class of the factor at the layer `Fin.revPerm i`. `exists_blockLabel_neV`: two different
  factor classes give two different block labels.
- `layerTensorReindexV`, `layerTensorCongrV`, `layerTensorEquivV hV a`: the tensor product of the
  layer factors identified with the Levi tensor of `layerDatumV hV a`, with formulas on pure
  tensors.
- `stdToAut_layer_memV`: for `x` in the unit group `J0 F (blkOf (layerShapeV hV a))` of the
  standard order, `stdToAut L a.basis _ (layerEquivV hV a) x ∈ L.unitFiltration 0`.
- `layerReduction_eq_leviProjectionV`: the reduction of this element on the layer `Fin.revPerm i`
  is the `i`-th Levi block of the reduction of `x` (`layerReduction_stdToAut_apply`).
- `inflation_tprodV`, `stdType_layer_tprodV`, and `layerTensorEquiv_inflationV`: under
  `layerTensorEquivV hV a`, the inflation `a.inflation` at this element is `stdType (layerDatumV hV
  a) x`.

The block ranks and reduction formulas use the split lattice coordinates of Bushnell and
Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993), §1.1, printed
pp. 19–24. The cuspidal class representatives and tensor reindexing put the inflated layer
representation of §8.3 in the standard finite parabolic coordinates. `LevelZeroTransport`
specializes these constructions to `V = Fin (m + 1) → F`.
