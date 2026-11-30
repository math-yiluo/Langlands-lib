# Standard coordinates for the centralizer chain of a split type

Module `Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerCoordinates`.

## Class transport

`factorClass_eq_of_label_comp_eq`: let `ψ : k ≃+* k'` be an isomorphism of fields with `k'`
finite, and `f`, `f'` irreducible cuspidal representations of `GL_r(k)`, `GL_{r'}(k)` on
`Fin d → ℂ`, `Fin d' → ℂ` whose composites with `glMap ψ.symm` are irreducible and cuspidal. If
the composites have the same positive cuspidal label over `k'`, then `⟨r, class of f⟩` and
`⟨r', class of f'⟩` are equal (the form of `LatticeChain.CuspidalLayerData.factorClass`). An
equivalence of the composites is an equivalence of `f` and `f'`, because `glMap ψ.symm` is
surjective.

## Coordinates

Setting as in `CentralizerChain`, with in addition the structure of a nonarchimedean local field
on `E` (`TopologicalSpace E`, `IsNonarchimedeanLocalField E`), cuspidal layer data `a` for `L_E`,
and `hV : Module.finrank E V = m + 1`. Let `a' = transportLayerData a`.

- `centralizerToAut : GL_{m+1}(E) ≃* Aut_E(V)` is `stdToAut` for the chain over `𝒪[E]`, the
  transported layer bases and `layerEquivV hV a'`. `centralizerToAut_mem`: for `x` in the unit
  group `J0 E (blkOf (layerShapeV hV a'))` of the standard order, `centralizerToAut x` lies in
  `L_E.unitFiltration 0 = U(𝔅)`.
- `centralizerTensorEquiv`: the tensor product of the layer factors of `a` identified with the
  Levi tensor of `layerDatumV hV a'` (`layerTensorTransport` followed by `layerTensorEquivV`).
- `centralizerTensorEquiv_inflation`: under this identification,
  `a.inflation (centralizerToAut x)` is `stdType (layerDatumV hV a') x`, for every `x` in the unit
  group of the standard order. This combines `layerTensorTransport_inflation` and
  `layerTensorEquiv_inflationV`.
- `isIrreducible_inflation` uses surjectivity of reduction from the unit group of the standard
  order onto the finite parabolic. The irreducible Levi tensor therefore gives an irreducible
  standard type. Its equivalence with the pullback of `a.inflation` implies that `a.inflation`
  is irreducible.
- `blockLabel_ne_of_separated`: suppose `a.factorClass i ≠ a.factorClass i'` whenever the layer
  indices satisfy `i < j ≤ i'`. Then for blocks `b`, `b'` of `layerShapeV hV a'` with
  `b < e - j ≤ b'`, where `e` is the period of the chain over `𝒪[E]`, the block labels of
  `layerDatumV hV a'` differ. The blocks list the layers in reversed order, so the first `e - j`
  blocks are the layers from `j` on.

These coordinates are used for the finite Harish-Chandra arguments behind Jacquet nonvanishing for
split types of positive level: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via
compact open subgroups* (1993), split types of level `(x, 0)` in (8.1.4), printed p. 267 (PDF
p. 279), and (8.3.3), printed p. 291 (PDF p. 303), source ID
`bushnell-kutzko-1993-admissible-dual-gln`. There `U(𝔅)/U^1(𝔅)` is identified with a product of
general linear groups over the residue field of `E` (printed pp. 24–26, §1.2).
