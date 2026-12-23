# Continuity and surjectivity of the finite Weil map

Module: `Langlands.Endoscopy.Cover.FiniteWeilMap`.

The theorem `Langlands.Endoscopy.Cover.finiteWeilMapStatement` proves
`Langlands.Endoscopy.Cover.FiniteWeilMapStatement` of `Langlands/Endoscopy/Cover/FiniteDescent.lean`:
for fields `F ⊆ E ⊆ K` (`IsScalarTower F E K`) with `E/F` finite and normal and `K/F` normal, a
group `W` with a topology and a homomorphism `q : W →* (K ≃ₐ[F] K)` that is continuous for the
Krull topology, the finite Weil map
`finiteWeilMap F E K q = (AlgEquiv.restrictNormalHom E).comp q : W →* (E ≃ₐ[F] E)` is continuous
for the Krull topology of `E ≃ₐ[F] E`, and it is surjective when `q` has dense range.

In `Langlands.Endoscopy.Cover.FiniteDescent` the group `W` acts on the lattices of a torus split
by `E` through `finiteWeilMap F E K q`, in the comparison of the χ-data embeddings of
Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6
(literature id `langlands-shelstad-1987-definition-transfer-factors`), over `E` and over `K`. The
theorem makes this action a continuous surjection `W → Gal(E/F)`. For `K` a separable closure of
`F` and `q` continuous with dense range, such as the map of a Weil group to the absolute Galois
group, it says that `W` maps continuously onto every finite Galois quotient `Gal(E/F)` with
`E ⊆ K`.

## Declarations

- `continuous_restrictNormalHom_of_finiteDimensional F E K`: for `E/F` finite and normal and
  `E` an `F`-subextension of `K` given by `IsScalarTower F E K`, restriction
  `AlgEquiv.restrictNormalHom E : (K ≃ₐ[F] K) →* (E ≃ₐ[F] E)` is continuous for the Krull
  topologies. Mathlib's `InfiniteGalois.restrictNormalHom_continuous` states this for an
  intermediate field of `K`; here `E` is an abstract field with an algebra map to `K`.
- `continuous_finiteWeilMap F E K hq`: for `q` continuous, `finiteWeilMap F E K q` is continuous.
- `finiteWeilMap_surjective F E K hq`: for `K/F` normal and `q` with dense range,
  `finiteWeilMap F E K q` is surjective.
- `finiteWeilMapStatement : FiniteWeilMapStatement`.

## Proof

Continuity of restriction. Let `E'` be the image of `E` in `K`, the field range of
`IsScalarTower.toAlgHom F E K`; it is finite-dimensional over `F` because it is isomorphic to `E`
(`AlgEquiv.ofInjectiveField`). The Krull topology of `E ≃ₐ[F] E` is discrete since `E/F` is finite
(Mathlib's instance `krullTopology_discreteTopology_of_finiteDimensional`). A homomorphism of
topological groups is continuous once it is continuous at `1` (`continuous_of_continuousAt_one`),
and with a discrete target this means that a neighbourhood of `1` maps to `1`. The subgroup of
`Aut(K/F)` fixing `E'` is open (`IntermediateField.fixingSubgroup_isOpen`, which needs `E'/F`
finite), and each of its elements `σ` restricts to the identity of `E`: by
`AlgEquiv.restrictNormal_commutes`, the image in `K` of `σ|_E(x)` is `σ(x)` for `x ∈ E`, which is
`x` since `x` lies in `E'`, and the algebra map `E → K` is injective.

Continuity of the finite Weil map is the composite of this continuous restriction with `q`.

Surjectivity. Let `τ ∈ Gal(E/F)`. Since `K/F` is normal, `τ` extends to some `σ ∈ Aut(K/F)`
(`AlgEquiv.restrictNormalHom_surjective`). The fibre of restriction over `τ` is the preimage of
the open set `{τ}` of the discrete space `E ≃ₐ[F] E`, so it is open in `Aut(K/F)`, and it contains
`σ`. A dense range meets every nonempty open set (`DenseRange.exists_mem_open`), so some
`q(w)` lies in the fibre, that is, `finiteWeilMap F E K q w = τ`.
