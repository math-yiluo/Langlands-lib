# The centre of `⁰G` is compact

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group of inner type
(`hR : R.IsInnerType`), with maximal compact subgroup `K = R.maximalCompact` and Cartan
involution `θ = R.cartan`. This module proves that the centre of `⁰G = R.zeroGroup` lies in `K`
and is therefore compact (`isCompact_center_zeroGroup`). The compactness of the centre of `⁰G`
in clause (o) of `CompactCentreTraceTransferStatement` (module
`Langlands.Representation.RealReductive.CompactCentreTraceTransfer`) follows from this proof that
the centre lies in `K`. A related fact is in Wallach 1988, 2.2.2, printed p. 49: the centre of the
connected subgroup of `G` with Lie algebra `⁰𝔤` is contained in `K`. Wallach's statement
concerns that connected subgroup; the module treats the centre of all of `⁰G`, which need not be
connected.

## Contents

All declarations are in the namespace `Langlands.RealReductive.RealReductiveGroup`.

- `cartan_mem_zeroGroup`: `⁰G` is stable under `θ`.
- `cartan_mem_center`: `θ` maps the centre of `G` to itself.
- `coe_toUnits_cartan_inv_mul`: the image of `θ(g)⁻¹ g` in `𝔸` is `g† g`.
- `commute_toUnits_of_mem_center`: the image in `𝔸` of a central element of `G` commutes with
  every element of `𝔤 = R.lieAlgebra`.
- `commute_of_commute_exp`: if `Z ∈ 𝔸` satisfies `Z† = Z` and `exp Z` commutes with `Y`, then
  `Z` commutes with `Y`.
- For `hR : R.IsInnerType`:
  - `mem_center_of_mem_center_zeroGroup`: the centre of `⁰G` is central in `G`.
  - `mem_maximalCompact_of_mem_center`: a central element of `G` that lies in `⁰G` lies in `K`;
    `mem_maximalCompact_of_mem_center_zeroGroup`: the centre of `⁰G` lies in `K`.
  - `isCompact_center_zeroGroup`: the centre of `⁰G` is compact.
  - `zeroGroupContinuousMulEquiv hR : (R.zeroReductive hR).zeroGroup ≃ₜ* R.zeroGroup`: the
    inclusion `⁰(⁰G) → ⁰G` as an isomorphism of topological groups, the homeomorphism
    `zeroGroupHomeomorph` (module
    `Langlands.Representation.RealReductive.ZeroReductiveProjection`) being multiplicative;
    `coe_zeroGroupContinuousMulEquiv` says that it is `Subtype.val`.

## Proofs

**Central elements of `⁰G` are central in `G`.** Write `g ∈ G` as `g = m a` with `m ∈ ⁰G` and
`a ∈ A_G` (`zeroProjection_mul_splitProjection`). A central element of `⁰G` commutes with `m`,
and with `a` because `A_G` is central (`splitComponent_commute`).

**Commuting with `𝔤`.** For `g` central in `G` and `Y ∈ 𝔤`, the functions
`t ↦ g exp(tY)` and `t ↦ exp(tY) g` agree, and their derivatives at `t = 0` are `g Y` and
`Y g`.

**Self-adjoint logarithms.** In the faithful regular representation `ρ` of `𝔸`
(`AlgebraInvolution.regularMatrix`), `Z† = Z` makes `ρ Z` self-adjoint, so `ρ Z` is the
logarithm `CFC.log` of `exp (ρ Z) = ρ (exp Z)`. A continuous function of a self-adjoint matrix
commutes with every matrix commuting with it (`Commute.cfc_real`), and `ρ` is injective.

**Central elements of `G` in `⁰G` lie in `K`.** Let `g ∈ ⁰G` be central and `h = θ(g)⁻¹ g`, with
image `g† g` in `𝔸`; `h` is central and lies in `⁰G`. The element `Z = log (g† g)` of `𝔤`
(`logGram`) satisfies `Z† = Z` and `exp Z = h`. As `h` commutes with `𝔤`, so does `Z`, so `Z`
lies in the split component `𝔞_G`. Since `exp Z = h ∈ ⁰G`,
`eq_zero_of_mem_lieSplitComponent_of_exp_mem` (module
`Langlands.Representation.RealReductive.ZeroGroupLieAlgebra`) gives `Z = 0`, so `g† g = 1` and
`g ∈ K`.

**Compactness.** `⁰G` is closed in `G` and `K` is compact, so `K` is compact as a subset of
`⁰G`. The centre of `⁰G` is closed (an intersection of the closed sets `{z | x z = z x}`) and
lies in `K`.
