# Vanishing of kernel coinvariants of compact induction over a split group

Module `Langlands.Representation.Induction.SplitKernelCoinvariantVanishing`,
namespace `Langlands.Induction`.

## Setting

`G` is a nonarchimedean, locally compact, Hausdorff topological group. `r : G →* L`
is a continuous homomorphism with a continuous section `s : L →* G`
(`r (s l) = l`), and its kernel `N = r.ker` is closed and is a limit of compact
subgroups (`Jacquet.Localization.IsLimitOfCompactSubgroups`). `H` is a closed
subgroup of `G` with `s (r h) ∈ H` for every `h ∈ H`. `σ` is a smooth complex
representation of `H`.

## Main theorem

`Langlands.Induction.compactInduced_mem_kernel_coinvariants_ker`: if every
vector of `σ` lies in the coinvariant relations
`Representation.Coinvariants.ker` of the restriction of `σ` to `H ∩ N`, then
every compactly induced function `f ∈ c-Ind_H^G σ` lies in the coinvariant
relations of the restriction of `compactInduced H σ` to `N`. In other words,
`(σ|_{H ∩ N})_{H ∩ N} = 0` implies `(c-Ind_H^G σ)_N = 0`.

## Proof as implemented

1. **Finite cover of the support.** For an open subgroup `W`, the support of
   a compactly induced function lies in finitely many double cosets `H x W`
   (`exists_finset_support_doubleCoset_cover`). This uses that the support
   projects to a compact subset of `H \ G` and that the projection is open.
   Closedness of the projected support comes from local constancy
   (`isLocallyConstant_eval`, `isClosed_quotientSupport_eval`).
2. **Kernel restrictions.** For `x ∈ G`, `kernelRestrict … x f` is the function
   `n ↦ f (n x)` on `N`. It lies in `c-Ind_{H ∩ N}^N σ`. For smoothness, let
   `K` be an open subgroup fixing `f` under right translation. Then the
   restriction is fixed under right translation by `N ∩ x K x⁻¹`, the
   preimage of `K` under `n ↦ x⁻¹ n x` on `N`, which is open in `N`: for `h`
   in it, `f ((n h) x) = f ((n x)(x⁻¹ h x)) = f (n x)`
   (`kernelRestrictSmooth`). Compact support modulo
   `H ∩ N` comes from the split-kernel coordinate `g ↦ s (r g)⁻¹ g`
   (`QuotientIntegration.splitKernelCoordinate`) and the double-coset cover
   (`quotientMap_kernel_eq_coordinate`, `isCompact_quotientSupport_kernelRestrict`).
   This step uses the hypothesis `s (r H) ⊆ H`. Kernel restriction at `x`
   intertwines `N` acting on `c-Ind_H^G σ` with `N` acting on
   `c-Ind_{H ∩ N}^N σ` through conjugation by `x`
   (`kernelRestrictIntertwining`).
3. **Vanishing over `N`.** `compactInduced_mem_coinvariants_ker` shows that,
   over a group in which every compact set lies in a compact subgroup,
   compact induction from a closed subgroup of a smooth representation with
   zero coinvariants has zero coinvariants. Its proof constructs Haar
   measures and a compatible quotient measure
   (`Haar.compactOpenCoverUnimodularity`,
   `QuotientIntegration.compatibleMeasureExists`). It then applies injectivity
   of the integration map `compactCoinvariantDesc` from
   `compactCoinvariantIntegralBijective`. Applied to the kernel restrictions,
   each `kernelRestrict … x f` is an `N`-relation. By
   `coinvariants_mem_ker_iff_compact`, each is already a relation for a compact
   open subgroup `C x` of `N`.
4. **Averaging.** `exists_kernel_compactOpen_normalized` chooses a compact open
   subgroup `K` of `N` with three properties: `W` normalizes it, it contains
   `x⁻¹ (C x) x` for the finitely many `x` of the cover, and `W` is a compact
   open subgroup fixing `f`. Let `a = kernelAverage … K f` be the
   average `Compact.averageMap` of `f` over `K`. Then `a` is fixed by `K` and,
   by `kernelAverage_fixed_of_normalizes` (via `Compact.orbitMean_map`), by `W`.
   At each `x` of the cover, `a (x) = 0`
   (`eval_kernelAverage_eq_zero_of_kernelRestrict`). The reason is that
   averaging commutes with the kernel-restriction intertwiner
   (`Compact.averageMap_commute`), and a relation for `x K x⁻¹` has zero
   average (`Compact.averageMap_eq_zero_iff`). Every point of the support
   has the form `h x w k⁻¹`, and `a` vanishes off `support(f) · K`
   (`eval_kernelAverage_eq_zero_of_forall`). Together these give `a = 0`.
   `Compact.averageMap_eq_zero_iff` then puts `f` in the `K`-relations, hence
   in the `N`-relations (`coinvariants_ker_comp_subgroup_le`).

Auxiliary lemmas: `Compact.orbit_comp_surjective`,
`Compact.orbitMean_comp_surjective`, `Compact.map_orbitMean_eq_zero`,
`coinvariants_ker_comp_le_of_range`, `coinvariants_ker_comp_le_of_range₂`,
`kernelConj`, `evalLinear`, `eval_compactFunctions_mul`. The extensionality
lemma `compactFunctions_ext` and the translation formula
`eval_compactInduced` are those of the module
`Langlands.Representation.Induction.OpenAdjunction`, which is imported for
these two lemmas only.

## Provenance and scope

This is an internal lemma, and its proof is new. It is a form of the
standard fact that the Jacquet module of a compactly induced representation
along a unipotent radical sees only the coefficient coinvariants (compare
Bernstein–Zelevinsky's exactness of coinvariants for limits of compact
subgroups). No statement here is attributed to an original source. There is
no admissibility, finite-length or unimodularity premise beyond those listed
in the setting. The universes of `G`, `L` and the coefficient space are
independent.
