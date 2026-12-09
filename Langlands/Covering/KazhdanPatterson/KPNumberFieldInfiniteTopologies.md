# Cover topologies at the infinite places of a number field

This module puts a group topology on the factor at each infinite place of the adelic cocycle data
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of the Kazhdan–Patterson
covers over a number field \(K\) containing a primitive \(n\)-th root of unity, such that the
projection to \(\mathrm{GL}_r\) of the completion is a local homeomorphism. At an infinite place the
cover is either a direct product (complex places, and real places with \(n=1\)) or, at a real
place with \(n=2\), the real metaplectic (spin) cover. The real spin topology is the Library's
`realSpinKPTopology` (module `Langlands.Covering.KazhdanPatterson.RealKPSpinPullback`).

## Direct products

- `LocalSplitData.ofMulEquivProd e he`: an extension \(E\) identified with \(A\times G\)
  compatibly with the projection has local splitting data over all of \(G\), with lift
  \(g\mapsto e^{-1}(1,g)\).
- `exists_topology_of_mulEquivProd e he`: hence \(E\) has a group topology for which the
  projection is a local homeomorphism (the topology of that local splitting data).

## Real places of order two

In the namespace `WeilHilbertSymbol`, for a real place \(w\) of \(K\) and a primitive square
root of unity in \(K\) (`hζ`):

- `rootsOfUnity_two_inv`: square roots of unity are their own inverses.
- `realPlaceRootsEquiv hζ hw : rootsOfUnity 2 K ≃* rootsOfUnity 2 ℝ` along the real embedding, and
  `realPlaceRingEquiv hw`, the identification of the completion with \(\mathbb R\).
- `realPlaceRootsEquiv_placeSteinbergSymbol` and `realPlaceRootsEquiv_kpNumberFieldPlacePairing`:
  through these identifications both the arithmetic Hilbert symbol `placeSteinbergSymbol` and the
  place pairing `kpNumberFieldPlacePairing` at \(w\) are the real quadratic Hilbert symbol
  `realQuadraticHilbertSymbol`. For the pairing: its value at \((a,b)\) is the symbol at
  \((b,a)\) (`kpNumberFieldPlacePairing_apply`), the inverse of the symbol at \((a,b)\)
  (`SteinbergSymbol.swap`), and square roots of unity are their own inverses.
- `realPlaceLinearHomeomorph hw r`: the induced homeomorphism
  \(\mathrm{GL}_r(K_w)\cong\mathrm{GL}_r(\mathbb R)\).
- **`exists_realPlaceTopology hζ hw c hc ρ s hcoeff`**: for \(n=2\), the extension of
  `kpPullbackCocycle (levelNormalizedCocycle s) (kpNumberFieldPlacePairing hζ (.inr w)) c` has a
  group topology with locally homeomorphic projection. Proof: the kernel of the Steinberg
  projection over \(\mathbb R\) is central (`typeASteinberg_ker_le_center_of_ringEquiv`). The
  homomorphisms \(\rho\) and \(\mathrm{realSpinSteinbergCoefficient}\circ(\text{change of field})\),
  transported to \(\mu_2(K)\), agree on all torus defects (by `hcoeff`,
  `realSpinSteinbergCoefficient_defect` and the comparison of symbols above), hence agree
  (`steinbergKernelCharacter_eq_one_of_defects`). Then `kpLevelCoefficientMapData` (removing the
  level normalization by the level cochain) and `kpPullbackMapData` (changing the field to \(\mathbb R\) and the
  coefficients to \(\mu_2(\mathbb R)\)) give a group isomorphism of the extension with that of
  `kpPullbackCocycle (steinbergPushoutCocycle hc' (realSpinSteinbergCoefficient r))
  realQuadraticHilbertSymbol c`, which is `realSpinKPCocycle r c` (`realSpinKPCocycle_eq_pushout`).
  The topology `realSpinKPTopology r c` is a group topology for which the projection is a covering
  map (`realSpinKP_isTopologicalGroup`, `realSpinKP_isCoveringMap`); its topology induced through
  the isomorphism has the required properties (`induced_mulEquiv_topology`, composing the
  projection with `realPlaceLinearHomeomorph`).

## All infinite places

**`exists_kpInfinitePlaceTopology hζ c hc ρ hJ s hs hcoeff w`**: for every infinite place \(w\) the
factor `(kpNumberFieldAdelicCocycleData …).localCocycle (.inr w)` has a group topology for which the
projection is a local homeomorphism.

- \(w\) real: \(n\in\{1,2\}\) (`eq_one_or_eq_two_of_isReal`). For \(n=1\) the roots of unity are
  trivial, so \(\rho=1\) and the place pairing is trivial, and `kpTrivialSymbolCoverEquiv` identifies
  the factor with a direct product. For \(n=2\) use `exists_realPlaceTopology`.
- \(w\) complex: the place pairing is trivial (`kpNumberFieldPlacePairing_of_isComplex`), so all
  torus defects go to \(1\) under \(\rho\) and \(\rho=1\)
  (`steinbergKernelCharacter_eq_one_of_defects`); `kpComplexPlaceCoverEquiv` identifies the factor
  with a direct product.
