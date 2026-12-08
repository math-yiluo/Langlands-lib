# Steinberg covers along ring isomorphisms of fields

This module is an internal tool: it makes the Steinberg-group construction of
the Kazhdan–Patterson covers of `GL_r` functorial in the field. The fields `F`
and `F'` may lie in different universes. The statements are standard
consequences of the presentation of Steinberg groups by generators and
relations; no source is cited for them.

## Steinberg groups

For any Steinberg presentation datum `D` and ring homomorphism `f : F →+* F'`,
the root generators `x_α(f t)` over `F'` satisfy the Steinberg relations over
`F` (`satisfiesSteinbergRelations_ringHom`: additivity is `map_add`; the rank-one
torus relation and the commutator relations are the corresponding relations
over `F'` at the images, since `f` commutes with the field operations and with
the integer structure constants). The universal property gives
`SteinbergGroup.map D f` with `x_α(t) ↦ x_α(f t)` (`map_rootGenerator`). It is
functorial (`map_comp`, `map_id`), sends torus defects to torus defects of the
image units (`map_torusDefect`), and for a ring isomorphism `e` the maps of `e`
and `e.symm` are inverse, giving `SteinbergGroup.congr D e`.

## Type A

`specialLinearGroup_coe_map` unfolds Mathlib's `Matrix.SpecialLinearGroup.map`
on matrices. `typeASteinbergProjection_map`: the projection to `SL_{r+1}`
commutes with change of coefficients; on a root generator both sides are the
transvection with entry `f t`, compared entrywise. Hence `SteinbergGroup.map`
restricts to the Steinberg kernels (`typeASteinbergKernelMap`), sending the
defect `typeASteinbergDefect α x y` to the defect of the image units
(`typeASteinbergKernelMap_defect`). `generalLinearMap_bijective`: change of
coefficients along a ring isomorphism is bijective on `GL_m`, with inverse the
change along `e.symm`. `typeASteinberg_ker_le_center_of_ringEquiv`: if the
Steinberg kernel over `F'` is central, so is the one over `F`, by transporting
commutators through the isomorphism `SteinbergGroup.congr`.

## Cocycle maps

Three general constructions of `NormalizedTwoCocycle.MapData` (cochain data
inducing homomorphisms of extensions over given coefficient and base maps):

- `GroupExtensionPushout.Section.centralPushoutMapDataOf`: for a section `s` of
  a surjection `q : W →* G` with central kernel and a kernel character `ρ`, a
  homomorphism `f : W →* σ.Extension` lying over `j ∘ q` and sending each kernel
  element `k` to `inl σ (fA (ρ k))` gives map data from the pushout cocycle
  `s.centralCocycle ρ hc` to `σ` over `fA` and `j`, with cochain
  `x ↦ (f (s x)).left`. The compatibility is the image under `f` of
  `s x * s y = k * s (x * y)` for the factor-set kernel element `k`.
- `CentralTwoCocycle.pullbackMapData`: map data pull back along homomorphisms
  `j`, `j'` into the base groups with `φ ∘ j = j' ∘ ψ`.
- `CentralTwoCocycle.pointwiseMulMapData`: map data persist after multiplying
  both cocycles by cocycles `c₂`, `d₂` with `d₂ (φ g, φ h) = f (c₂ (g, h))`.

## Kazhdan–Patterson covers

Fix a ring isomorphism `e : F ≃+* F'`, an isomorphism `μ : A ≃* A'` of
coefficient groups, central Steinberg kernels (`hc`, `hc'`) and kernel
characters `ρ`, `ρ'` with `ρ' (typeASteinbergKernelMap e k) = μ (ρ k)` (`hρ`).

- `steinbergPushoutMapData`: map data from `steinbergPushoutCocycle hc ρ` to
  `steinbergPushoutCocycle hc' ρ'` over `μ` and `SL(e)`, from
  `centralPushoutMapDataOf` applied to the pushout homomorphism over `F'`
  composed with `SteinbergGroup.map e`; the kernel condition is `hρ`.
- `kpPullbackMapData`: for bimultiplicative `H`, `H'` with
  `H' (e x) (e y) = μ (H x y)` (`hH`), map data between the determinant-twisted
  pullbacks `kpPullbackCocycle (steinbergPushoutCocycle hc ρ) H c` and its
  analogue over `F'`, over `μ` and `GL(e)`: pull `steinbergPushoutMapData` back
  along the determinant embeddings (`determinantEmbedding_map`) and multiply by
  the determinant twists, which correspond by `hH` and
  `Matrix.GeneralLinearGroup.map_det`.
- `steinbergKPCocycleRingEquiv`: for `n` invertible in both fields and `A`,
  `A'` of exponent dividing `n`, the extensions of `steinbergKPCocycle` over `F`
  and over `F'` are isomorphic: compose `steinbergKPCocycle_equiv` over `F`, the
  isomorphism from `kpPullbackMapData` (bijective as `μ` and `GL(e)` are), and
  the inverse of `steinbergKPCocycle_equiv` over `F'`.
  `steinbergKPCocycleRingEquiv_right`: it lies over `GL(e)`;
  `steinbergKPCocycleRingEquiv_inl`: on the central coefficients it is `μ`.
