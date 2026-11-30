# A nonfundamental derived stratum gives a simple character of smaller depth

Module `Langlands.BushnellKutzko.NonfundamentalDerivedCharacterProof` proves
`NonfundamentalDerivedCharacterStatement` (BK93 (8.1.10)–(8.1.13)) as the theorem
`nonfundamentalDerivedCharacterByPropagation`. The work is in `nonfundamentalDerivedCharacter_of_propagation`,
which derives it from `PositiveDepthCharacterPropagationStatement` (BK93 (8.1.7) for characters);
the latter is the theorem `positiveDepthCharacterPropagation` of the module
`PositiveDepthCharacterPropagationProof`. Both propositions are stated in the module
`PositiveDepthCharacterStepReduction`, whose page fixes the notation used here.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), literature ID
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, the argument from (8.1.10)
to (8.1.13), printed pp. 271–273 (PDF pp. 283–285). BK93 argue by contradiction with a minimal
choice of `m/e(𝔄)`; the Lean proof constructs the simple stratum `[𝔄', n', m', β]` of smaller
depth and the simple character of it that occurs in `π` directly.

## Setting

`[𝔄, n, m, β]` is a simple stratum in `F^N` with `m = j + 1 ≥ 1`, `θ ∈ C(𝔄, m − 1, β)`,
`c ∈ 𝔓^{-m}`, `E = F[β]` and `s` a tame corestriction relative to `E/F` such that the derived
stratum `[𝔅, m, m − 1, s(c)]` is not fundamental, and `π` is an irreducible smooth
representation containing `θ ψ_c` on `H^m(β, 𝔄)`.

## Auxiliary results

- `exists_chain_of_not_isFundamental` (the lattice part of (8.1.10) and (8.1.13)). For a chain
  `𝓛` normalized by `E^×`, `m ≥ 1` and `c ∈ 𝔓^{-m}(𝓛)` with `[𝔅, m, m − 1, s(c)]` not
  fundamental, there are a chain `𝓜` normalized by `E^×`, `m' ≥ 0` and
  `p ∈ 𝔓^{-m}(𝓛) ∩ 𝔓^{-m'}(𝓜)` with `s(p) = s(c)`, `𝔓^{m'+1}(𝓜) ⊆ 𝔓^m(𝓛)` and
  `m' e(𝓛) < m e(𝓜)`. Since the stratum is not fundamental, the coset `s(c) + 𝔔^{1-m}` contains
  a nilpotent element. The approximation theorem (2.3.1)
  (`PureApproximation.exists_compatible_chain_of_isNilpotent`) gives `𝓜` and an exponent `j'`
  such that every `E`-linear element of `s(c) + 𝔓^{1-m}(𝓛)` lies in `𝔓^{j'}(𝓜)`, with
  `-j' e(𝓛) < m e(𝓜)`. Taking differences, the `E`-linear part of `𝔓^{1-m}(𝓛)` lies in
  `𝔓^{j'}(𝓜)`; it contains `1`, so `j' ≤ 0`, and we put `m' = -j'`. Then (1.2.10)
  (`PureApproximation.endFiltration_le_of_restrict_le`) gives `𝔓^{1-m}(𝓛) ⊆ 𝔓^{-m'}(𝓜)`, and
  trace duality (`LatticeChain.mem_endFiltration_iff_trace_mul`) gives
  `𝔓^{m'+1}(𝓜) ⊆ 𝔓^m(𝓛)`. Finally `s(c) ∈ 𝔓^{-m'}(𝓜)`, and (1.3.12)
  (`PureApproximation.exists_corestriction_eq_of_mem`) gives `p` with `s(p) = s(c)` in
  `𝔓^{-m}(𝓛) ∩ 𝔓^{-m'}(𝓜)`; this is the use of (8.1.13) in the source.
- `exists_simpleStratum_of_normalized` ((1.4.13)). If `[𝔄, n, r, β]` is simple and `𝓜` is
  normalized by `F[β]^×` with `m' e(𝔄) < r e(𝓜)`, then `[𝓜, n', m', β]` is simple, where
  `-n'` is the `𝓜`-valuation of `β`. The valuation comes from
  `PureApproximation.exists_valuation_of_normalized`, the critical-exponent bound from
  `PureApproximation.criticalExponent_lt_of_normalized`.
- `exists_simpleCharacter_extension` ((3.3.21), iterated). For `i ≤ k < n`, every
  `θ ∈ C(𝔄, k, β)` is the restriction of some `θ₁ ∈ C(𝔄, i, β)`, by induction on `k` using
  the surjectivity of restriction `C(𝔄, k, β) → C(𝔄, k + 1, β)` in
  `simpleCharacterRestrictionTheorem`.
- `exists_simpleCharacter_transfer_of_lt` ((3.6.1) with (3.3.21)). For simple strata
  `[𝔄, n, j + 1, β]` and `[𝔄', n', m', β]` with `m' e(𝔄) < (j + 1) e(𝔄')`, every
  `θ ∈ C(𝔄, j, β)` agrees on `H^{j+1}(β, 𝔄) ∩ H^{m'+1}(β, 𝔄')` with some
  `θ' ∈ C(𝔄', m', β)`. With `e = e(E/F)`, `e(𝔄) = e e₁` and `e(𝔄') = e e₂`
  (`elementRamification_period_factorization`) and `k' = ⌊m'/e₂⌋`, the depth inequality
  gives `e₁ k' ≤ j`, so `j₁ = min(j, e₁ k' + e₁ − 1)` satisfies `j₁ ≤ j` and
  `⌊j₁/e₁⌋ = k'`. The character `θ` extends to `θ₁ ∈ C(𝔄, j₁, β)`, and the transfer
  theorem (`simpleCharacterTransferReduction` applied to `pureStratumSimpleApproximation`,
  `simpleStratumGroupProperties`, `simpleCharacterRestrictionTheorem` and
  `simpleCharacterChoice`) gives `θ' ∈ C(𝔄', m', β)` agreeing with `θ₁`, hence with `θ`, on the
  intersection.
- `traceTwistedCharacter_apply`: `θ ψ_c (h) = θ(h) ψ_A(c (h − 1))`.
- `containsAutCharacter_traceTwistedCharacter_of_corestriction_eq` ((8.1.12) with (1.4.10)).
  If `c, c' ∈ 𝔓^{-m}` have `s(c) = s(c')` and `π` contains `θ ψ_c`, then `π` contains
  `θ ψ_{c'}`. `SplitBlocks.exists_conj_twist_character` (applied to the stratum
  `[𝔄, n, 0, β]`) gives a unit `g` normalizing `H^m(β, 𝔄)` with
  `θ ψ_c (g h g⁻¹) = θ ψ_{c'}(h)`; if `v ≠ 0` is an eigenvector of `π` for `θ ψ_c`, then
  `π(g⁻¹) v` is an eigenvector for `θ ψ_{c'}`.

## The proof of `nonfundamentalDerivedCharacter_of_propagation`

Let `𝓜`, `m'` and `p` be given by `exists_chain_of_not_isFundamental` for the chain of
`[𝔄, n, m, β]`. Since `s(p) = s(c)`, `π` contains `θ ψ_p`. By
`exists_simpleStratum_of_normalized`, `T = [𝓜, n', m', β]` is a simple stratum; choose a
defining sequence for it (`Stratum.exists_exact_definingSequenceChoice`) and let
`θ' ∈ C(𝓜, m', β)` be given by `exists_simpleCharacter_transfer_of_lt`. The proposition
(8.1.7) is applied to `θ ψ_p`, the subgroup `K = H^{m'+1}(β, 𝓜)` and the character `θ'`:

- `K ≤ U^{m'+1}(𝓜) ≤ U^m(𝔄)`, because `𝔓^{m'+1}(𝓜) ⊆ 𝔓^m(𝔄)`;
- for `g ∈ K ∩ H^m(β, 𝔄)`, `p (g − 1) ∈ 𝔓^{-m'}(𝓜) 𝔓^{m'+1}(𝓜) ⊆ 𝔓^1(𝓜)`, so
  `ψ_p(g) = 1` (`SplitBlocks.traceCharacter_eq_one`), and `θ ψ_p (g) = θ(g) = θ'(g)`.

Hence `π` contains `θ'`, that is `ContainsSimpleCharacter ψF π T` with `T.r = m' ≥ 0`, and
`m' e(𝔄) < m e(𝓜)` is the required depth inequality.

## The theorem `nonfundamentalDerivedCharacterByPropagation`

`nonfundamentalDerivedCharacterByPropagation` is `nonfundamentalDerivedCharacter_of_propagation` applied to
`positiveDepthCharacterPropagation`.
