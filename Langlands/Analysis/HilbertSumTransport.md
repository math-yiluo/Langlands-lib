# Transport of irreducible subrepresentations and Hilbert sums along isometries

The module `Langlands.Analysis.HilbertSumTransport` (namespace `Langlands.Analysis`) proves that a
linear isometric equivalence `e : X ≃ₗᵢ[ℂ] Y` of complex inner product spaces carries irreducible
closed invariant subspaces and internal Hilbert sum decompositions of `X` to those of `Y`.
Images of subspaces are `Submodule.map` along the linear equivalence underlying `e`.

## Declarations

- `IsIrreducibleSubrepresentation.map_linearIsometryEquiv`: let `ρ` and `σ` be representations of
  a group `H` on `X` and `Y`, and suppose `e (ρ h x) = σ h (e x)` for all `h` and `x`. If `V` is an
  irreducible closed invariant subspace of `ρ` (`IsIrreducibleSubrepresentation`, module
  `Langlands.Representation.Unitary.DiscretePart`: closed, nonzero, invariant, and with no closed
  invariant subspaces other than `0` and `V`), then its image under `e` is one of `σ`.
- `IsIrreducibleSubrepresentation.map_subtype`: let `S` be a closed subspace of `X` and `σ` a
  representation of `H` on `S` that agrees with `ρ` on the vectors of `S`. If `P` is an
  irreducible closed invariant subspace of `σ` (a subspace of `S`), then its image in `X` is an
  irreducible closed invariant subspace of `ρ`.
- `top_le_topologicalClosure_iSup_of_isHilbertSum`: for `X` complete and an internal Hilbert sum
  `IsHilbertSum ℂ (fun i => Q i) (fun i => (Q i).subtypeₗᵢ)` of complete subspaces `Q i`, the
  closure of `⨆ i, Q i` is all of `X`.
- `isHilbertSum_map_linearIsometryEquiv`: for `X`, `Y` complete and an internal Hilbert sum of
  closed subspaces `Q i` of `X`, the images of the `Q i` under `e` form an internal Hilbert sum
  of `Y`.

## Proofs

**Irreducible subspaces.** The image of `V` is closed because `e` is a homeomorphism. It is
nonzero because `e` is injective. It is invariant because `e⁻¹ (σ h y) = ρ h (e⁻¹ y)`. Let `W` be
a closed `σ`-invariant subspace of the image. Its preimage `W'` under `e` is a closed
`ρ`-invariant subspace of `V`, so `W'` is `0` or `V`. Accordingly `W` is `0` or the image of `V`,
because `y ∈ W` exactly when `e⁻¹ y ∈ W'`.

**Restriction to a closed subspace.** The image of `P` in `X` is closed, because the inclusion of
the closed subspace `S` is a closed embedding. It is nonzero and invariant because `σ` agrees with
`ρ`. A closed `ρ`-invariant subspace `W` of the image pulls back to a closed `σ`-invariant subspace
of `P`, which is `0` or `P`. Since `W` lies in the image of `S`, `W` is `0` or the image of `P`.

**Density.** The isometry `ℓ²(Q) → X` of the orthogonal family is surjective (the definition of
`IsHilbertSum`), and its range is the closure of `⨆ i, Q i` (Mathlib's
`OrthogonalFamily.range_linearIsometry`, with `Q i` the range of its inclusion).

**Hilbert sums.** The images are closed, hence complete. For `i ≠ j`, vectors `v` and `w` in the
images of `Q i` and `Q j` satisfy `⟪v, w⟫ = ⟪e⁻¹ v, e⁻¹ w⟫ = 0`, because `e⁻¹` preserves inner
products and the family `Q` is orthogonal. For density, `e⁻¹ y` lies in the closure of `⨆ i, Q i`
for every `y ∈ Y`. Since `e` is continuous and maps `⨆ i, Q i` into the sum of the images
(`Submodule.map_iSup`), `y = e (e⁻¹ y)` lies in the closure of that sum. Mathlib's
`IsHilbertSum.mkInternal` assembles the conclusion.
