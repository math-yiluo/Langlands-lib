# The Lie algebra of `⁰G` and the decomposition `𝔤 = ⁰𝔤 ⊕ 𝔞_G`

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with Lie algebra
`𝔤 = R.lieAlgebra` and split component `𝔞_G = R.lieSplitComponent`. The subspace
`R.lieZeroGroup` (module `Langlands.Representation.RealReductive.CartanSubgroupPolar`) consists
of the `X ∈ 𝔤` with `exp (t X) ∈ ⁰G` for every real `t`. For groups of inner type this module
proves the decomposition `𝔤 = ⁰𝔤 ⊕ 𝔞_G`, writing `⁰𝔤` for `R.lieZeroGroup`, and identifies `⁰𝔤`
with the Lie algebra of the real reductive group `R.zeroReductive hR` on `⁰G` (module
`Langlands.Representation.RealReductive.ZeroReductive`). The decomposition is the Lie algebra
counterpart of the product decomposition `G = ⁰G × A_G` (Wallach 1988, 2.2.2, printed p. 48;
Borel–Wallach 2000, 0.3.2, printed p. 5). The module derives it from the Library's
`exists_characterLog_trace` and `splitComponentProduct`.

## Contents

All declarations are in the namespace `Langlands.RealReductive.RealReductiveGroup`.

- `lieTraceBilinForm`: the positive trace form `involutionTraceForm R.dagger`,
  `B(x, y) = Tr(L_{x† y}) + Tr(L_{y† x})`, restricted to `𝔤`, as a bundled bilinear form
  (`LinearMap.BilinForm`); `lieTraceBilinForm_apply`, `lieTraceBilinForm_isRefl`. The module
  `Langlands.Representation.RealReductive.KFiniteLaplacian` defines the same pairing as the
  real-valued function `lieTraceForm` of two arguments.
- `isCompl_lieSplitComponent_orthogonal`: `𝔞_G` and its `B`-orthogonal complement are
  complementary subspaces of `𝔤`.
- `orthogonal_lieSplitComponent_le_lieZeroGroup`: the `B`-orthogonal complement of `𝔞_G` lies
  in `R.lieZeroGroup`.
- `lieSplitProjection : 𝔤 →ₗ[ℝ] 𝔞_G`: the projection onto `𝔞_G` along the orthogonal
  complement, and `sub_lieSplitProjection_mem_lieZeroGroup`: `Y - lieSplitProjection Y` lies
  in `R.lieZeroGroup`.
- For `hR : R.IsInnerType`:
  - `eq_zero_of_mem_lieSplitComponent_of_exp_mem`: if `Y ∈ 𝔞_G` and `exp Y ∈ ⁰G` then
    `Y = 0`; `eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup`: `𝔞_G ∩ R.lieZeroGroup = 0`.
  - `mem_lieAlgebra_zeroReductive`: an element `X ∈ 𝔸` lies in
    `(R.zeroReductive hR).lieAlgebra` if and only if `X ∈ 𝔤` and `X ∈ R.lieZeroGroup`;
    `lieAlgebra_zeroReductive_le`.
  - `zeroLieInclusion hR : (R.zeroReductive hR).lieAlgebra →ₗ⁅ℝ⁆ 𝔤`: the inclusion as a
    morphism of real Lie algebras, with `coe_zeroLieInclusion`, `zeroLieInclusion_injective`,
    `zeroLieInclusion_mem_lieZeroGroup` and `exists_zeroLieInclusion_eq` (its image is
    `R.lieZeroGroup`).
  - `coe_exp_zeroReductive`: the exponential of `R.zeroReductive hR` is that of `R`,
    `(exp₀ Y : G) = exp (ι Y)`.
  - `lieZeroProjection hR : 𝔤 →ₗ[ℝ] (R.zeroReductive hR).lieAlgebra`, `Y ↦ Y - lieSplitProjection Y`,
    and `zeroLieInclusion_lieZeroProjection_add`: `ι (lieZeroProjection Y) + lieSplitProjection Y = Y`.

## Proofs

**The complement.** Since `R.dagger` is a positive involution, `B(X, X) > 0` for `X ≠ 0`
(`involutionTraceForm_self_pos`). An `X ∈ 𝔞_G` orthogonal to `𝔞_G` has `B(X, X) = 0`, so
`X = 0`; `LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint` turns this into
complementarity.

**The complement lies in `R.lieZeroGroup`.** By `mem_lieZeroGroup_iff_exp` and
`mem_zeroGroup_iff_abs`, `X ∈ R.lieZeroGroup` means that `|χ(exp X)| = 1` for every continuous
character `χ : G → ℝˣ`. By `exists_characterLog_trace` (module
`Langlands.Representation.RealReductive.SplitComponentZeroGroup`) the logarithm of `|χ ∘ exp|` is
`B(Z, ·)` for some `Z ∈ 𝔞_G`; for `X` orthogonal to `𝔞_G` it vanishes at `X`.

**`𝔞_G ∩ ⁰𝔤 = 0`.** The Library's `splitComponentProduct` proves
`SplitComponentProductStatement`. Its part (o) gives an integral weight basis `b` of `𝔞_G` and
says that `Y ∈ 𝔞_G` with `R.toUnits (exp Y) ∈ R.zeroHull b` is `0`; for groups of inner type,
part (ii) says that `g ∈ ⁰G` if and only if `R.toUnits g ∈ R.zeroHull b`. Together:
`Y ∈ 𝔞_G` with `exp Y ∈ ⁰G` is `0`.

**The Lie algebra of `⁰G`.** `R.zeroReductive hR` embeds `⁰G` into `𝔸ˣ` through `R.toUnits`,
so `X` is in its Lie algebra when every `exp (t X)` is the image of an element of `⁰G`. Such an
element is `R.exp (t X)` by injectivity of `R.toUnits`, which gives both directions;
`coe_exp_zeroReductive` follows from the same injectivity.
