# Residues of pure tensors with a local factor in the kernel of the long intertwining integral

The module `Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsStatement` defines the
property `Langlands.KazhdanPatterson.KPThetaPlaceKernelSectionsProperties` and states the
proposition `Langlands.KazhdanPatterson.KPThetaPlaceKernelSectionsStatement`: the residue `θ(f₀)`
of the Eisenstein series vanishes on a section coming from a pure tensor whose local factor at one
added place lies in the kernel of the local long intertwining integral. The module states the
proposition and does not prove it.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 118 (page 85 of
  the PDF scan): the space `𝓕_*(ω')` is regarded as the restricted tensor product `⊗_v V(ω'_v)` of
  the local principal series, and the composite `⊗_v V(ω'_v) → 𝓕₀(ω) → V_θ`, `f ↦ f₀ ↦ θ(f₀)`,
  is considered; by Theorem II.2.1 (p. 118, from Theorem II.1.4) `V_θ` is the restricted tensor
  product of the local spaces `V₀(ω_v)`, the images of the local long intertwining operators
  `I_{w₀}`, and the composite factors through `⊗_v I_{w₀,v}`.

The statement is the consequence of this factorization used for the relations `(*)` of p. 119: if
the factor at `v` of a pure tensor is killed by `I_{w₀,v}`, the residue of the corresponding
section is zero.

## Notation

The notation is that of `KPThetaWhittakerPlaceRelationsStatement.md`,
`KPThetaWhittakerPlaceCorrectionStatement.md` and
`KPLocalExceptionalSphericalWhittakerStatement.md`. `D` is a restricted product of local covers of
`GL_r` by `A` (`RestrictedProductCocycleData`), `D.RestrictedLocalCovers` the restricted product of
the local extensions and `D.coverMap` its map onto the adelic extension. The space
`𝓕_*(ω') = borelInducedFunctions (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB ω'`
is formed with the adelic topology `D.adelicTopology` and the lifted unipotent family
`U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`; `𝓕₀(ω) = kpEisensteinSections D c σ hOpen
hπ hA hσ ω`; `χ_v = kpLocalSphericalCharacter D H hB ω' v`; `kpLocalInducedFunctions D hA v (H v) χ_v`
and `kpLocalLongIntertwiningIntegral D hA v μv` are the local induced functions and the long
intertwining integral of `KPLocalExceptionalSphericalWhittakerStatement`.

## `KPThetaPlaceKernelSectionsProperties D c hOpen hπ hA σ hσ ε`

The data and hypotheses are those of `KPThetaWhittakerPlaceRelationsProperties` without the
additive character `ψ`: an exceptional quasicharacter `ω` with exponent `l`
(`IsKPEisensteinCharacter`, `IsKPEisensteinExponent`, `IsKPAdelicExceptionalCharacter`), root
characters `χ i j` with completed L-functions `Λ i j`, the continued Eisenstein series `Eis`
meromorphic on `U` with a residue `θ` (`IsKPExceptionalResidue`), a maximal abelian family `H`
(`IsKPLocalMaximalAbelianFamily`) with `hc` and `hB`, and a character `ω'` with
`IsKPStarCharacter`. The property asserts a finite set `S₀` of places such that for every finite
`S ⊇ S₀` and every place `v ∉ S` the following holds. Let

- `f ∈ 𝓕_*(ω')` be nonzero, with local factors `Φ w`: `f(coverMap x) = ∏ᶠ_w Φ w (x w)` for every
  `x` in `D.RestrictedLocalCovers`, `Φ w = 1` on `D.liftedLevel w` for every `w ∉ S`, and `f` right
  invariant under `D.liftedLevelAway S`;
- `μv` be a Haar measure on `K_v` with `IsKPPlaceHaar v μv`;
- `φ ∈ kpLocalInducedFunctions D hA v (H v) χ_v` with `kpLocalLongIntertwiningIntegral D hA v μv φ`
  identically zero.

Then there are `f₀' ∈ 𝓕₀(ω)` and `f' ∈ 𝓕_*(ω')` such that

- `f₀'(g) = ∑'_t f'(σ(t) g)`, the sum over `t ∈ T(K) / kpRationalPowerCenterTorus D c σ` through the
  representatives `Quotient.out t`, `σ(t)` being the image of the diagonal matrix of `t`;
- `f'(coverMap x) = ∏ᶠ_w Φ'_w(x w)` with `Φ' = Function.update Φ v φ`, the factors of `f` with the
  factor at `v` replaced by `φ`;
- `f'` is right invariant under `D.liftedLevelAway (S ∪ {v})`;
- `θ(f₀') = 0`.

The update and the set `S ∪ {v}` (`insert v S`) are formed with classical decidable equality of
places.

`KPThetaPlaceKernelSectionsStatement` asserts the property on the number field cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of `KPThetaWhittakerStatement`,
with its rational lift `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every topology on
the local extensions making them topological groups with `hOpen` and `hπ` and every injective
`ε : μ_n(K) →* ℂˣ`, with the data and quantifiers of `KPThetaWhittakerPlaceRelationsStatement`
except the Haar measure on `𝔸_K`.

## Relation to the source

Kazhdan and Patterson identify `f ∈ 𝓕_*(ω')` with an element of `⊗_v V(ω'_v)`; a pure tensor is an
`f` with local factors `Φ w` as above, and `f'` is the pure tensor with the factor `φ` at `v`. Its
existence is part of the statement: `f'` is well defined and satisfies the law of `𝓕_*(ω')` because
`f ≠ 0`, so that the factor `Φ v` satisfies the local law of `kpLocalInducedFunctions` with the
character `χ_v` (compare `kpLocalSphericalCharacter`), the remaining factors absorbing the rest of
`ω' δ^{1/2}`. The section `f₀'` is the image of `f'` under the map `𝓕_*(ω') → 𝓕₀(ω)` of p. 118.
The vanishing `θ(f₀') = 0` is the factorization of `f₀ ↦ θ(f₀)` through `⊗_v I_{w₀,v}`
(Theorem II.2.1). In the form of `KPExceptionalGlobalKernelStatement`, `θ(f₀') = 0` if and only if
the normalized global long intertwining operator `Ĩ_{w₀}(f₀', ω)` vanishes; on the section of a
pure tensor, `I_{w₀}` is the product of the local long intertwining operators, and the normalized
limit keeps the factor at `v`, which is zero. The kernel of `kpLocalLongIntertwiningIntegral` does not depend on the Haar
measure `μv` or on the normalization of the local operator. At an exceptional `ω` the character
`χ_v` lies in the cone of absolute convergence of the integral, so that this kernel is that of the
operator `I_{w₀}` of Kazhdan and Patterson (Proposition I.2.4).
