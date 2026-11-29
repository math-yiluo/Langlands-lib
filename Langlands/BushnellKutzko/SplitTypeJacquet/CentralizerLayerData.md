# Cuspidal layer data on the centralizer chain over the valuation ring of `E`

Module `Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerLayerData`. Setting as in
`CentralizerChain`; `C` is the chain over `𝒪[E]`.

- `transportLayerData a`: for cuspidal layer data `a` of `L_E` (`LatticeChain.CuspidalLayerData`),
  the cuspidal layer data of `C` with the ranks and dimensions of `a` at the layer
  `Fin.cast _ i`, the transported layer bases (`transportBasis`) and the factors
  `a.factor _ ∘ glMap (residueEquivE φ).symm`. The correspondence of invariant subspaces
  along a surjective homomorphism (`subrepCompOrderIso`) preserves irreducibility, and
  `isCuspidal_comp_glMap` preserves cuspidality.
- `glMap_layerReduction_transport`: for `g ∈ L_E.unitFiltration 0`, the entrywise image under
  `(residueEquivE φ).symm` of the reduction of `g` on the `i`-th layer of `C` in the transported
  basis is the reduction of `g` on the layer `Fin.cast _ i` of `L_E` (from
  `layerReduction_transfer`).
- `layerTensorTransport a`: the reindexing of `⨂_i (Fin (a.dim i) → ℂ)` from `Fin L_E.period` to
  `Fin C.period` (`PiTensorProduct.reindex` along `finCongr`), with `layerTensorTransport_tprod`.
- `layerTensorTransport_inflation`: `layerTensorTransport a (a.inflation g w)` equals the inflation
  of `transportLayerData a` at the same element `g` (as an element of `C.unitFiltration 0`) applied
  to `layerTensorTransport a w`. On pure tensors both sides are the tensor of the factors applied
  to the layer reductions, which agree by `glMap_layerReduction_transport`.

This transports the cuspidal factors in the finite layer description of
Bushnell and Kutzko (1993), (8.1.4), printed p. 267 (PDF p. 279), between
the residue field of the integral closure and the coordinate residue field
of `E`.
