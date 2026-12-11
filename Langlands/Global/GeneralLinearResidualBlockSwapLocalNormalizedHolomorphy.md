# Local holomorphy of the normalized block swap on the closed right half-plane

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global normalized operator `N` of the interchange of two cuspidal blocks is the
product of the local normalized operators. The local components of cuspidal representations with
unitary central characters are irreducible and unitary. Proposition I.10 (p. 639) holds over every
local field. It shows that the normalized operator of such blocks is holomorphic, with nonzero
value, for parameters slightly to the left of the unitary axis. This module proves that, for the cuspidal data of
a residual block swap, all these local operators are holomorphic at every parameter `z` with
`0 ≤ Re z`.

The conclusion is the predicate `IsBlockSwapLocalNormalizedHolomorphicAt` of the module
`GeneralLinearResidualBlockSwapGlobalNormalizedHolomorphy`. Under that predicate, the theorem
`exists_analyticAt_eventuallyEq_blockSwapGlobalNormalizedValue` there shows that the global
normalized block-swap value has a removable singularity.

## The local factors as p-adic objects

The global normalized value uses, at a finite place `v`, the two blocks
`Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) c₀ c₁`. Here `c₀` and `c₁` are
the local factors `D.localFactor v` and `Dd.localFactor v` of the two spectral presentations,
read as smooth representations for the canonical topology of the completion. The finite
holomorphy theorem `cuspidalFiniteBlockSwapHolomorphy` of the Library
(module `CuspidalFiniteBlockSwapHolomorphyProof`) is stated for the p-adic objects
`(D.localComponent v).padicObject hI hA` of the local components.

- `nonempty_canonRep_iso_padicObject D v hI hA`: the local factor at `v`, read for the canonical
  topology, is isomorphic in the smooth category to the p-adic object of the local component. The
  proof turns the representation equivalence `nonempty_canonRep_equiv_localComponent` (module
  `GeneralLinearResidualBlockSwapFiniteNormalizationAssembly`) into an isomorphism with
  `SmoothRep.mkIso`.

## Finite places

- `twoBlockFactors_normalizedHolomorphicAt_of_iso hcoc htemp hT₀ hT₁ D Dd v hI₀ hA₀ hI₁ hA₁ ψ ν
  c₀ c₁ h₀ h₁`. Let `D` and `Dd` be spectral presentations of cuspidal realizations `T₀` (rank
  `r + 1`) and `T₁` (rank `t + 1`) with unitary central characters
  (`HasUnitaryCentralCharacter`). Assume their local components at `v` are irreducible and
  admissible, and let `c₀ ≅` the p-adic object of `D`, `c₁ ≅` the p-adic object of `Dd`. Assume
  the cocycle relation `NormalizedCocycleStatement` and the tempered holomorphy
  `TemperedHolomorphyStatement` of the p-adic normalized operators. Then there is `ε > 0` such
  that for every `z` with `-ε < Re z`, the normalized operator of the interchange of the blocks
  `c₀`, `c₁` (for the additive character `ψ` and the self-dual measure `ν`) is holomorphic at
  `balancedTwoBlockParameter z`, and every value there is nonzero.

  The proof follows the proof of `cuspidalFiniteBlockSwapHolomorphy`, with the blocks `c₀`, `c₁`
  in place of the p-adic objects. The local components are generic and unitarizable
  (`cuspidalUnitaryLocalGenericity`, `cuspidalUnitaryLocalUnitarity`). So
  `Classification.unitaryGenericExhaustion` writes each as a product
  `δ_1[v_1] × ⋯ × δ_q[v_q]` of square-integrable representations with `|v_l| < 1/2`. Composing
  with `h₀` and `h₁` gives the same presentation of `c₀` and `c₁`. The blocks `c₀`, `c₁` are
  irreducible and admissible, because these properties are transported along the isomorphisms
  (`Clifford.isIrreducible_of_equiv`, `isAdmissible_iff_of_equiv`). The margin is
  `ε = min(1, min_l (1 - 2|v_l|))`. The real part of the difference of the two coordinates of
  `balancedTwoBlockParameter z` is `Re z` (`balancedTwoBlockParameter_sub`), so for `-ε < Re z`
  the refined parameter satisfies the bound of `refinedParameter_neg_one_lt`.
  `squareIntegrableRefinement_holomorphic_ne_zero` then gives holomorphy and nonvanishing.
- `localFactorBlocks_normalizedHolomorphicAt`: the case `c₀`, `c₁` = the local factors of `D` and
  `Dd`, by `nonempty_canonRep_iso_padicObject`.

## All places

`BlockSwapLocalHolomorphyInputs` is the conjunction of the three local analytic inputs used here:

- `NormalizedCocycleStatement`, the cocycle relation of the p-adic normalized operators;
- `TemperedHolomorphyStatement`, their holomorphy for tempered blocks;
- `UnitaryHolomorphyStatement`, the archimedean form of Proposition I.10.

`isBlockSwapLocalNormalizedHolomorphicAt_of_nonneg hloc hT hT' D Dd S hI₀ hA₀ hI₁ hA₁ ψv ν hR hC
a hz` combines the two kinds of places. Its setting is that of the global
normalized value:

- `D` and `Dd` are spectral presentations of cuspidal realizations `T` and `dualRealization T'`
  with unitary central characters;
- their local components at the places of the finite set `S` are irreducible and admissible;
- `bR`, `bC` are place parameters of `T`, and `bR'`, `bC'` are place parameters of
  `dualRealization T'`.

Assume `BlockSwapLocalHolomorphyInputs` (`hloc`). Then for every `z` with `0 ≤ Re z` and every
family of units `a`,
`IsBlockSwapLocalNormalizedHolomorphicAt D Dd S ψv ν (standardPairBlocks bR bR' bC bC' hbC hbC') a z`
holds. At a place `v ∈ S` this is `localFactorBlocks_normalizedHolomorphicAt`, since
`-ε < 0 ≤ Re z`. At the infinite places it is `standardPairBlocks_normalizedHolomorphicAt_of_nonneg`
(module `GeneralLinearResidualBlockSwapStandardArchimedeanHolomorphy`).

This file does not prove `NormalizedCocycleStatement`, `TemperedHolomorphyStatement` or
`UnitaryHolomorphyStatement`; its theorems take them as hypotheses.
