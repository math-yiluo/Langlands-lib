# Detecting isomorphisms of free pro-`p` groups by characters

Module `Langlands.Correspondence.Laumon.FreeProPMaps` (namespace `Langlands.Henniart.Laumon`).
It proves part 3 of `FreeProPComparisonStatement` from
`Langlands.Correspondence.Laumon.ProPCoverComparison`. This is Katz, *Local-to-global extensions
of representations of fundamental groups* (Ann. Inst. Fourier 36 (1986)), (2.3.7), p. 96, after
Shatz, *Profinite groups, arithmetic, and geometry*, Chapter III, Proposition 23. Let
`φ : G₁ → G₂` be a continuous homomorphism of free pro-`p` groups (`IsFreeProPGroup`). Then:

- `φ` is surjective if and only if precomposition `χ ↦ χ ∘ φ` is injective on continuous
  `𝔽_p`-characters (`G₂ →ₜ* Multiplicative (ZMod p)`);
- `φ` is bijective if and only if this precomposition is bijective.

Throughout, `p` is a prime (`Fact p.Prime`), and in the section on maps `G₁` and `G₂` lie in
one universe `u`, as `IsFreeProPGroup` requires.

## Images of open subgroups

`isOpen_map_of_surjective`: let `φ : G →* H` be a continuous surjective homomorphism from a
compact topological group to a Hausdorff topological group. Then the image of an open subgroup
`U` is open. The image is compact, hence closed. Its index divides the finite index of `U`
(`Subgroup.index_map_dvd`), so it is finite. A closed subgroup of finite index is open
(`Subgroup.isOpen_of_isClosed_of_finiteIndex`).

## Surjectivity

- `injective_comp_of_surjective`: if `φ` is surjective, precomposition with `φ` is injective on
  characters. Two characters that agree on the image of `φ` are equal.
- `surjective_of_injective_comp`: let `G₁` be compact and `G₂` pro-`p` (`IsProPGroup`). If
  precomposition with `φ` is injective on characters, then `φ` is surjective. Proof: the image
  `S` of `φ` is compact, hence closed. If `S ≠ G₂`, then
  `Langlands.ProP.exists_ne_one_le_ker` gives a nontrivial character `χ` of `G₂` with open
  kernel containing `S`. It is continuous (`Langlands.ProP.continuous_of_isOpen_ker`), and
  `χ ∘ φ = 1 ∘ φ`, so injectivity gives `χ = 1`, a contradiction.

## Bijectivity

`bijective_comp_of_bijective`: let `G₁` be compact and `G₂` Hausdorff. If `φ` is bijective,
precomposition is bijective. Injectivity is `injective_comp_of_surjective`. For surjectivity,
`φ` is a homeomorphism (`Continuous.homeoOfEquivCompactToT2`), so its inverse `ψ` is a
continuous homomorphism, and a character `χ₁` of `G₁` equals `(χ₁ ∘ ψ) ∘ φ`.

`ker_le_of_surjective_comp`: let `G₁` and `G₂` be free pro-`p`, `φ` surjective, and
precomposition with `φ` surjective on characters. Then `ker φ` lies in every open normal
subgroup `U` of `G₁`. Proof. Let `y : I → G₂` be the free generating family of `G₂`, which
converges to `1`. The image `V = φ(U)` is an open normal subgroup of `G₂`
(`isOpen_map_of_surjective`).

1. Choose `z j ∈ G₁` with `φ (z j) = y j`, taking `z j ∈ U` when `y j ∈ V`. Only finitely many
   `y j` lie outside `V`, so only finitely many classes `π (z j)` in the finite `p`-group
   `G₁ ⧸ U` are nontrivial (`π` is the projection).
2. Freeness of `G₂` gives a homomorphism `σ : G₂ → G₁ ⧸ U` with open kernel and
   `σ (y j) = π (z j)`.
3. Claim: `σ ∘ φ = π`. Their equalizer `S` contains `ker (σ ∘ φ) ⊓ U`, so it is open, hence
   closed. Suppose `S ≠ G₁`. Then `Langlands.ProP.exists_ne_one_le_ker` gives a nontrivial
   character `χ₁` of `G₁` with open kernel containing `S`. By hypothesis `χ₁ = χ₂ ∘ φ` for a
   continuous character `χ₂` of `G₂`. Each `z j` lies in `S`, so `χ₂ (y j) = χ₁ (z j) = 1`.
   Compose `χ₂` with `MulEquiv.ulift.symm` to get a homomorphism into
   `ULift.{u} (Multiplicative (ZMod p))`, a `p`-group of order `p` in universe `u`. It has open
   kernel and sends every `y j` to `1`, as does the trivial homomorphism. The uniqueness clause
   of freeness then makes `χ₂` trivial, so `χ₁ = 1`, a contradiction.
4. For `g ∈ ker φ`, `π g = σ (φ g) = 1`, that is `g ∈ U`.

`injective_of_bijective_comp`: if `G₁` and `G₂` are free pro-`p` and precomposition with `φ`
is bijective on characters, then `φ` is injective. Proof: `φ` is surjective by
`surjective_of_injective_comp`. Let `g ≠ 1`. The group `G₁` is profinite, so there is an open
normal subgroup `U` inside the open neighbourhood `{g}ᶜ` of `1`
(`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`). Then `g ∉ U`, so `g ∉ ker φ`
by `ker_le_of_surjective_comp`.

## The comparison

`freeProP_bijective_iff_and_surjective_iff φ hG₁ hG₂`: for free pro-`p` groups `G₁`, `G₂` and a
continuous homomorphism `φ : G₁ →ₜ* G₂`,

```
(Function.Bijective φ ↔ Function.Bijective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ) ∧
  (Function.Surjective φ ↔ Function.Injective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ)
```

This is exactly the third conjunct of `FreeProPComparisonStatement`. The proof combines the
results above. The compactness of `G₁` and the Hausdorff property of `G₂` come from
`IsProPGroup`.
