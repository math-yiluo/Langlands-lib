# Inflation of the finite Levi type to the fine congruence product

Module `Langlands.BushnellKutzko.SplitTypeJacquet.FineTypeInflation`. Notation as in
`MaximalJQuotient` and `FineParabolicQuotient`.

`A` is a lattice chain over `𝒪[F]` normalized by `Eˣ`, `𝔄` its hereditary order and
`𝔅 = 𝔄 ∩ End_E(V)`. `M` is a stratum whose chain is normalized by `Eˣ`, with element the image
of a generator `β` of `E/F`, with `U(𝔄) ≤ U(𝔄_M)`, and whose relative chain has period one and
the same zeroth lattice as the relative chain of `A`. `a` is cuspidal layer data on the relative
chain of `A`, with Levi tensor `(layerDatumV hV _).leviRep`, the tensor product of the layer
factors as a representation of the block diagonal subgroup of `GL_{m+1}(𝓀[E])`.

- `fineLayerRepresentation : Representation ℂ (U(𝔅) U¹(𝔄)) _` is the Levi tensor composed with
  `fineLeviReduction`. `fineLayerRepresentation_apply_congruence`: it is trivial on `U¹(𝔄)`.
- `fineLayerRepresentationEquiv`: the restriction of `fineLayerRepresentation` to `U(𝔅)`,
  along `relativeUnitFiltrationEquiv`, is equivalent to `a.inflation`, by the linear
  equivalence `centralizerTensorEquiv`. For a unit `u` of `𝔅`, the inverse of
  `centralizerUnitEquiv` gives the same `E`-linear map as an element of `U(𝔅_M)`; its
  coordinate matrix in the adapted basis lies in the block upper triangular integral group of
  the shape (`stdToAut_mem_unitFiltration_zero_iff`), and `fineLeviReduction_apply_fineUnits`
  with `centralizerTensorEquiv_inflation` compares the two actions.
- `fineSimpleJ_le_fineProduct`: for a simple stratum `S` of second index zero with the same
  element as `M`, `J(β, 𝔄_S) ≤ U(𝔅_S) U¹(𝔄_S)`, from `simpleJ_eq_sup`.
- `fineLayerRepresentation_comp_simpleJEquiv`: let `S` be such a stratum with chain `A`. A
  representation `ξ` of `J = J(β, 𝔄)` that is trivial on `J¹` and whose restriction to `U(𝔅)`
  is equivalent to `a.inflation` is equivalent to the restriction of `fineLayerRepresentation`
  to `J`. Since `U(𝔅)` normalizes `J¹` (`relativeUnits_le_normalizer_simpleJOne`), every
  element of `J = U(𝔅) J¹` is a product `b u`; both representations send `u` to the identity,
  and they agree on `b` by `fineLayerRepresentationEquiv`.
- `fineLayerRepresentation_comp_fineParabolic`: let `M` be simple of second index zero with a
  choice `q` of defining sequence, and `U¹(𝔄_M) ≤ U¹(𝔄)`. The restriction of
  `fineLayerRepresentation` to `P = U(𝔅) J¹(β, 𝔄_M)` equals `parabolicRep` composed with
  `fineParabolicReduction`. This is `fineLeviReduction_comp_fineParabolic`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). In the proof of (8.3.5), printed p. 296 (PDF p. 308), the factor `σ` of a type
`κ ⊗ σ` on `J(β, 𝔄)` "extends to a representation of `U(𝔅) U¹(𝔄)` which is null on `U¹(𝔄)`";
`fineLayerRepresentation` is this extension, and `fineLayerRepresentation_comp_simpleJEquiv`
recovers `σ` from it. In the proof of (8.3.3), printed p. 292 (PDF p. 304), the image of
`U(𝔅)` in `U(𝔅_M)/U¹(𝔅_M)` is a parabolic subgroup whose Levi factor carries `σ`;
`fineLayerRepresentation_comp_fineParabolic` is the corresponding identity on
`U(𝔅) J¹(β, 𝔄_M)`. The matrix descriptions are derived in this Library.
