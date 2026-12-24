# The split word model

The module `Langlands.Endoscopy.Weighted.FacetSplitWordModel` constructs, from
the pinned root datum of a chart, a rational split chart over a field `k` whose
root vectors are word vectors. Both theorems are in the namespace
`Langlands.Endoscopy.Weighted.SplitWordModel`. Together with
`chart_root_eq_reflectionWord` (module
`Langlands.Endoscopy.Weighted.FacetSplitWordData`) they prove the word model
`Facet.splitWordModel` in `Langlands.Endoscopy.Weighted.FacetSplitModelProof`.

Notation: `D` is a based root datum, `W` a set of its roots, `w : Facet.Words W`
a system of words, and `k̄ = AlgebraicClosure k`.

## A split group over `k` with the given root datum

`exists_splitPinning k L w b₀ hidx₀`. Let `pM` be a split pinning of an affine
group scheme over any field `K₀`, and `L : LeviCoordinates pM D W`. Let
`b₀ : w.base ≃ pM.base.support` match the base of the words with the simple
roots of `pM`, such that `L.index (b₀ j) = j` for every `j`. Then there are a
connected reductive group `G` over `k` and a split pinning `q` of `G`, with Levi
coordinates `L' : LeviCoordinates q D W` and a matching
`b : w.base ≃ q.base.support` that satisfies the same index condition.

Proof. The root datum of `pM` is moved to one indexed by
`ULift (Fin (Nat.card pM.rootIndex))`, with characters the copy
`LocalModel.CopyX D` of `D.X` (through `L.weight` and `LocalModel.weightCopy`)
and cocharacters its dual (`RootDatum.map`). It stays reduced
(`LocalModel.isReduced_map`). The existence of split reductive groups,
`splitReductiveExistence` (module `Langlands.GroupScheme.Reductive.SplitExistence`),
gives a connected reductive group `G` over `k` with a split maximal torus `T`, a
root datum `Q` of `(G, T)` and an equivalence `E` from the moved datum to `Q`.
Composing with `LocalModel.mapEquiv` gives an equivalence `E₀` from the root
datum of `pM` to `Q`. So `Q` is reduced (`isReduced_of_equiv`). The pinning
`q` has the base `pM.base.map E₀` and the root vectors of
`RootPinning.ofSplitMaximalTorus`. The Levi coordinates are
`transportLevi L E₀`, and the matching is `b₀` followed by
`pM.base.supportMapEquiv E₀`. The index condition holds because the index map
of the transported coordinates undoes `E₀.indexEquiv`.

## The split chart of a split pinning

`exists_splitChart q L w b₀ hidx₀ hw`. Let `q : SplitPinning G` be a split
pinning over `k`, with `L : LeviCoordinates q D W` and a matching `b₀` as above.
Assume `hw`: every root `a` of `W` is the reflection word of its word applied to
the root of its starting simple root. Then there is a split chart
`M : Facet.SplitChart W k` with `M.FromWords w` and `M.Rational`.

Construction.

1. The Galois pinning data are `p = galoisPinning q k̄`, with split pinning
   `ps = q.baseChangeField`. They are split: the Galois action is trivial
   (`galoisPinning_galoisAction`). The Levi coordinates `L'` are `L` transported
   along `q.baseChangeRootDatumEquiv`, and the matching `b` is `b₀` followed by
   `q.baseChangeSimpleEquiv`.
2. Over `k`, every simple root has a normalized root parametrization
   (`q.nonempty_normalizedRootParametrization`, module
   `Langlands.GroupScheme.Rational.NormalizedRootExistenceProof`).
   `KostantRootMaps.ofNormalized` turns a choice of them into Kostant root maps
   `r₀` with unit coefficients. Their scalar extension to `k̄` is
   `m = r₀.fieldBaseChange`.
3. The raw root vector at `a` is
   `raw a = adjoint _ k̄ (∏ m.simpleLift (b j)) (ps.pinning.rootVector (b (w.start a)))`,
   with the product over the word of `a`.
4. Weight. The weight of `D.datum.root a` under `L'` is the product of the
   simple reflections of the word applied to the starting simple root. This
   follows from `hw` and `Facet.InitialExpansion.weight_reflectionWord`. So
   `raw a` lies in that weight space
   (`KostantRootMaps.simpleWord_mem_weightSpace`). It is nonzero because the
   adjoint action is invertible and the root vectors of the pinning are nonzero.
5. The expansion is the linear equivalence
   `Facet.InitialExpansion.decomposition ps L' raw` (precomposed with
   `Facet.InitialExpansion.toralEquiv L'` on the torus factor), followed by the
   comparison `Lie.kernelBaseChangeLinearEquiv k k̄ G k̄`. Its value at `(X, z)` is
   the torus tangent vector of `X` plus `∑ a, z a • raw a`. This gives the
   `toral` and `roots` fields of the split chart.

The chart comes from the words with the matching `b`, the root maps `m` and the
index condition, and its raw root vectors are the word vectors by definition.

Rationality.

- Tangent clause. For `σ ∈ Gal(k̄/k)` and `X`, the Galois action on the
  expansion of `(X, 0)` is computed through `Lie.baseChangeGaloisEquiv` and
  `galois_toral`. The transported torus tangent vector `torusTangent q.torus σ ξ`
  has the coordinates `σ ∘ X`. This uses `torusTangent_character` and the triviality of the Galois
  representation on the split torus. A torus tangent vector of a split torus is
  determined by its coordinates (`IsToralTangent.eq_of_isSplitTorus`). So the
  image is the expansion of `(σ ∘ X, 0)`.
- Root clause. The comparison sends the product of simple lifts over `k̄` to the
  scalar extension of the product of the simple lifts of `r₀` over `k`
  (`KostantRootMaps.affineBaseChangeEquiv_simpleLift`, multiplicativity). It
  sends the starting root vector to the scalar extension of the root vector of
  `q` (`kernelBaseChange_rootVector`). Then `splitChart_root_fixed` gives
  `σ • M.root a = M.root a`.
