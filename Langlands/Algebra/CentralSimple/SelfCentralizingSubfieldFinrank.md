# Self-centralizing subfields of central division algebras

Module: `Langlands.Algebra.CentralSimple.SelfCentralizingSubfieldFinrank`.

Let `B` be a finite-dimensional central division algebra over a field `E`, and let
`ι : P →ₐ[E] B` be an `E`-algebra map from a field `P`.

- `subfieldBimoduleMap ι : P ⊗[E] Bᵐᵒᵖ →ₐ[E] Module.End E B` sends `p ⊗ b` to the
  endomorphism `x ↦ ι(p) x b` (`subfieldBimoduleMap_tmul`). It is the composite of
  `Algebra.TensorProduct.map ι (AlgHom.id E Bᵐᵒᵖ)` with `AlgHom.mulLeftRight E B`.
- `subfieldBimoduleMap_injective`: this map is injective. The first factor is injective
  because tensoring over the field `E` preserves injective linear maps
  (`Module.Flat.rTensor_preserves_injective_linearMap`); the second is injective because it
  underlies the Library's algebra equivalence `envelopingEquiv E B` for a finite-dimensional
  central simple algebra.
- `finrank_sq_of_centralizer_le`: if every element of `B` commuting with `ι(P)` lies in
  `ι(P)`, then `[P : E]² = dim_E B`.

The last statement is the classical fact that a maximal subfield of a central division
algebra of dimension `n²` has degree `n` over the centre, in the form needed here: the
hypothesis is that `ι(P)` is its own centralizer.

## Proof of `finrank_sq_of_centralizer_le`

Make `B` a `P`-vector space through left multiplication by `ι`, and let `𝒜` be the image of
`subfieldBimoduleMap ι`, an `E`-subalgebra of `End_E(B)`.

1. Every element of `𝒜` is `P`-linear, since `ι(P)` is commutative: on a pure tensor,
   `ι(p) (ι(a) x b) = ι(a) (ι(p) x) b`.
2. `B` is a simple `𝒜`-module: right multiplications by elements of `B` lie in `𝒜`, and in a
   division ring they move any nonzero element to any other.
3. An endomorphism `h` of the `𝒜`-module `B` commutes with right multiplications, so
   `h(y) = h(1) y`; it also commutes with left multiplication by `ι(P)`, so `h(1)`
   commutes with `ι(P)` and by hypothesis equals `ι(p₀)` for some `p₀`. Hence every
   `P`-linear map `f : B → B` commutes with every `𝒜`-endomorphism of `B`.
4. The Jacobson density theorem (`jacobson_density`), applied to such an `f` and to a finite
   `E`-basis of `B`, gives an element of `𝒜` agreeing with `f` on the basis, so `f ∈ 𝒜`.
   Together with step 1, `𝒜` is the space of `P`-linear endomorphisms of `B`, seen inside
   `End_E(B)`.
5. Counting `E`-dimensions: by injectivity `dim_E 𝒜 = [P : E] · dim_E B`, while the space of
   `P`-linear endomorphisms has `E`-dimension `dim_P B · dim_E B`
   (`Module.finrank_linearMap`). Hence `[P : E] = dim_P B`, and the tower law
   (`Module.finrank_mul_finrank`) gives `dim_E B = [P : E] · dim_P B = [P : E]²`.
