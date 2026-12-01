# The Galois embedding of a finite separable extension

Module `Langlands.Correspondence.Laumon.GaloisTransportEmbedding`.

## Setting

Let `KX → KY` be a field extension, `ΩX` an extension of `KX` and `ΩY` an extension of `KY`.
Let `τ : ΩY ≃+* ΩX` be a ring isomorphism that is the identity on `KX`. Precisely,
`hτ : ∀ a : KX, τ (algebraMap KY ΩY (algebraMap KX KY a)) = algebraMap KX ΩX a`.

When `ΩY` and `ΩX` are separable closures of `KY` and `KX` and `KY / KX` is finite separable,
such a `τ` exists. It extends a `KX`-embedding `KY → ΩX`, because `ΩX` is also a separable
closure of `KY`. Conjugation by `τ` then identifies `Gal(ΩY/KY)` with the open subgroup
`Gal(ΩX/τ(KY))` of `Gal(ΩX/KX)`. The representations of `Gal(ΩX/KX)` induced from
`Gal(ΩY/KY)` are formed along this embedding.

## Sources

The construction supplies the inclusion of Galois groups underlying two applications of
induction.

* Serre, *Local Fields* (`serre-1979-local-fields`), Chapter VI, §2, Proposition 4 and its
  corollary, printed pp. 101–102 (PDF pp. 108–109). For a finite Galois extension `L / K`, the
  subgroup `H` of `G = Gal(L/K)` corresponding to a subextension `K' / K` is `Gal(L/K')`, and the
  corollary computes the conductor of a character of `H` induced to `G`. With `KX = K`,
  `KY = K'`, `ΩX = ΩY = L` and `τ` the identity, the range of `galoisTransportHom` is this `H`,
  of index `[K' : K]`.
* Raynaud, Séminaire Bourbaki 286 (`raynaud-1965-bourbaki-286-euler-poincare`), §4, Lemme 1 and
  its proof, printed pp. 133–134 (PDF pp. 6–7, the cover counted as page 1). For a finite
  separable extension `K' / K` of function fields and the normalization `f : C' → C` of `C` in
  `K'`, the lemma compares a sheaf `A'` on `C'` with `f_* A'`. Its proof compares the generic
  terms with the factor `[K' : K]` and uses, through Proposition 1(c) (printed p. 131), the
  Galois group `Gal(L/K')` as a subgroup of `Gal(L/K)` for a finite Galois extension `L / K`
  containing `K'`. For absolute Galois groups, `galoisTransportHom` gives the corresponding
  inclusion `Gal(K'^sep/K') → Gal(K^sep/K)` for a chosen isomorphism `τ` of separable closures
  over `K`.

## Definitions

* `galoisTransportHom τ hτ : (ΩY ≃ₐ[KY] ΩY) →* (ΩX ≃ₐ[KX] ΩX)` sends `σ` to `τ σ τ⁻¹`
  (`galoisTransportHom_apply`: `x ↦ τ (σ (τ⁻¹ x))`).
* `galoisTransportAlgHom τ hτ : KY →ₐ[KX] ΩX` is `b ↦ τ (b)`.
* `galoisTransportField τ hτ : IntermediateField KX ΩX` is the image `τ(KY)`, the field range
  of `galoisTransportAlgHom`.

## Results

* `galoisTransportHom_injective`: `galoisTransportHom τ hτ` is injective.
* `range_galoisTransportHom`: the range is the fixing subgroup of `galoisTransportField τ hτ`.
* `index_range_galoisTransportHom` (`[IsGalois KX ΩX]`): the index of the range is
  `Module.finrank KX KY`.
* `finiteIndex_range_galoisTransportHom` (instance, `[IsGalois KX ΩX]
  [FiniteDimensional KX KY]`): the range has finite index. This is the hypothesis
  `[ι.range.FiniteIndex]` of `Langlands.FiniteRepresentation.induceAlong`.

## Proofs

Injectivity: conjugating back by `τ⁻¹` recovers `σ`. For the range, an automorphism `τ σ τ⁻¹`
fixes `τ(b)` for `b ∈ KY`, because `σ` fixes `b`. Conversely, if `g` fixes `τ(KY)`, then
`τ⁻¹ g τ` is a `KY`-automorphism of `ΩY` with image `g`. The index is Mathlib's `IntermediateField.finrank_eq_fixingSubgroup_index`
for the Galois extension `ΩX / KX`, applied to `τ(KY)`. The `KX`-isomorphism
`AlgEquiv.ofInjectiveField` transports the degree of `τ(KY)` to that of `KY`. A finite
extension has positive degree, so the index is nonzero.
