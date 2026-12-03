# The torsion Fourier kernel on the chart at infinity

The module `Langlands.Correspondence.Laumon.InfiniteTorsionKernelChart` describes the torsion
kernel `Langlands.Henniart.Laumon.infiniteFourierTorsionKernel k T ψ` of
`Langlands.Correspondence.Laumon.KernelAcyclicity` near the point at infinity of the dual
projective line. All declarations are in the namespace `Langlands.AlgebraicGeometry`.

## Setting

`k` is a field and `D' = ℙ¹_k` is the dual projective line, with the affine chart
`ProjectiveLine.affineChart (t ↦ [t : 1])` and the chart at infinity
`ProjectiveLine.infinityChart (z ↦ [1 : z])` of weil-conjectures. The torsion kernel lives on
`𝔸¹_{D'}`. It is the extension by zero, along the open immersion `A × A' ↪ 𝔸¹_{D'}`,
`(x, y) ↦ (x, [y : 1])`, of the Artin–Schreier sheaf of the pairing `x y`.

| Declaration | Meaning |
| --- | --- |
| `fourierPlaneChartOpen k` | the open immersion `A × A' ↪ 𝔸¹_{ℙ¹_k}`, built from `AffineSpace.isPullback_map` and `AffineSpace.map` of the affine chart |
| `fourierPairingPoint k` | the pairing `x y` (`AffineSpace.stdPairing`) as a point of `𝔸¹_k` on `A × A'` |
| `infinityChartMap w` | for `w : Y₀ ⟶ 𝔸¹_k`, the map `𝔸¹_{Y₀} ⟶ 𝔸¹_{ℙ¹_k}` induced by `w` followed by the chart at infinity |
| `infinityChartCoord w`, `infinityChartBase w` | the function `z = w^* z` on `Y₀` and the structure morphism `Y₀ ⟶ Spec k` |
| `infinityChartPlanePoint w` | the point `(x, 1 / z) : D(z) ⟶ A × A'` |

`fourierPlaneChartOpen k` is definitionally the open immersion of
`Langlands.Correspondence.Laumon.KernelAcyclicity`. The torsion kernel equals
`(fourierPlaneChartOpen k)_! (fourierPairingPoint k)^* ℒ_ψ` by `rfl`.

## Main results

| Declaration | Statement |
| --- | --- |
| `AffineSpace.opensRange_map` | the image of `𝔸ⁿ_f` for an open immersion `f` is the preimage of the image of `f` |
| `infinityChartMap_preimage` | the preimage of `A × A'` under `infinityChartMap w` is `D(z)` |
| `infinityChartPlanePoint_snd_affineChart` | the point `1 / z` of the affine chart is the point `z` of the chart at infinity |
| `isPullback_infinityChartPlanePoint` | `D(z)` is the base change of `A × A' ↪ 𝔸¹_{ℙ¹_k}` along `infinityChartMap w` |
| `infinityChartPlanePoint_pairing` | on `D(z)` the pairing `x y` is `x / z` |
| `nonempty_iso_upperStar_infiniteFourierTorsionKernel` | `(infinityChartMap w)^* (infiniteFourierTorsionKernel k T ψ) ≅ infinityKernelSheaf (infinityChartBase w) (infinityChartCoord w) ψ` |

The last isomorphism holds for a finite field `k`, a commutative ring `T` in universe `u + 1` in
which `#k` is invertible, and a character `ψ : AddChar k T`. Its target is the sheaf
`j_! ℒ_ψ(x / z)` of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityKernel`.

## Proofs, as implemented

- `AffineSpace.opensRange_map` writes `𝔸ⁿ_f` as the isomorphism `isoPullback` followed by a
  pullback projection, and uses `Scheme.Hom.opensRange_pullbackFst`.
- `infinityChartMap_preimage` composes preimages. It uses `AffineSpace.map_over`, the
  weil-conjectures lemma `ProjectiveLine.infinityChart_preimage_opensRange_affineChart` (a point
  of the chart at infinity lies in the affine chart exactly where `z ≠ 0`), and
  `Scheme.preimage_basicOpen_top`.
- `infinityChartPlanePoint_snd_affineChart` is the weil-conjectures chart transition
  `ProjectiveLine.homOfVector_comp_affineChart_eq` for the unit `1 / z`.
- `infinityChartPlanePoint_comm` compares both composites to `𝔸¹_{ℙ¹_k}` on the structure
  morphism (the chart transition) and on the coordinate (`x` on both sides). Then
  `isPullback_infinityChartPlanePoint` follows from `IsOpenImmersion.isPullback` and the preimage
  computation.
- `infinityChartPlanePoint_pairing` evaluates `stdPairing = pr₁^* x · pr₂^* y` at `(x, 1 / z)`.
- The final isomorphism composes lower-shriek base change along the cartesian square
  (`lowerShriekBaseChangeIso`), the composition isomorphism for pullbacks, and the equality of
  points `infinityChartPlanePoint_pairing`.

## Source

N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ.
Math. IHÉS 62 (1985), proof of Théorème (2.4.1), printed p. 159, use `ξ = X₀/X₁ = 1/x` on the
first factor. Relabelling that factor as the dual `y`-line gives `z = 1/y` and the pairing
`x/z` in this module.
