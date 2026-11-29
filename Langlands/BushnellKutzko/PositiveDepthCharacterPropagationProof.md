# BK93 (8.1.7) for characters

This module proves `PositiveDepthCharacterPropagationStatement` (stated in
`PositiveDepthCharacterStepReduction`) as the theorem `positiveDepthCharacterPropagation`.
The source is Bushnell–Kutzko (1993), *The admissible dual of GL(N) via compact open
subgroups* (registered source `bushnell-kutzko-1993-admissible-dual-gln`), Proposition (8.1.7)
and Lemma (8.1.8), printed pp. 270–271 (PDF pp. 282–283).

## Statement

Let `[𝔄, n, m, β]` be a simple stratum `S` with `m = j + 1 ≥ 1` and defining sequence `q`, let
`θ ∈ C(𝔄, m − 1, β)` be a simple character of `H^m(β, 𝔄)`, let `c ∈ 𝔓^{-m}`, and let `π` be a
smooth representation of `GL_n(F)` containing `ϑ = θ ψ_c` (`traceTwistedCharacter`) on
`H^m(β, 𝔄)`. If `K ≤ U^m(𝔄)` is a subgroup and `χ : K → ℂˣ` a character with `χ(k) = ϑ(k)` for
`k ∈ K ∩ H^m(β, 𝔄)`, then `π` contains `χ`. The statement assumes `π` irreducible; the proof
does not use that hypothesis.

## Proof

The proof applies `CharacterPropagation.exists_eigenvector_of_le` (module
`HeisenbergCharacterPropagation`) to the group `Aut = (End_F F^n)ˣ`, acting on `π` through the
identification with `GL_n(F)`, with

* `U = U^m(𝔄)`, `J = J^m(β, 𝔄)`, `H = H^m(β, 𝔄)`, and the given `K` and `χ`;
* `N = U^k(𝔄)` for `k = k₀ + m`, where `simpleCharacter_trivial_on_deep_units` gives a `k₀ ≥ 1`
  with `U^{k₀}(𝔄) ⊆ H^m(β, 𝔄)` and `θ` trivial on `U^{k₀}(𝔄)`.

The hypotheses of `exists_eigenvector_of_le` are verified as follows.

* `N ≤ H ≤ J ≤ U`: from the choice of `k₀`, `simpleCharacterPairing` (which gives `H ≤ J`),
  and `simpleJGroup_le_unitFiltration`.
* `U` normalizes `N`, which has finite index in `U`: `U^k(𝔄)` is normalized by `U^0(𝔄)`
  (`inv_mul_mul_mem_unitFiltration`), and its finite index in `U^1(𝔄)`
  (`unitFiltration_finiteIndex_in_one`) passes to `U^m(𝔄)` by multiplicativity of the
  relative index.
* `ϑ` is trivial on `N`: `θ` is trivial on `U^k(𝔄)` by the choice of `k₀`, and `ψ_c` is trivial
  on `U^{m+1}(𝔄)` (`filtrationTraceCharacter_eq_one`).
* The commutator conditions. For `x, y ∈ U^m(𝔄)` the commutator `⁅x, y⁆` lies in `U^{2m}(𝔄)`
  (`commutatorElement_mem_unitFiltration`), hence in `U^{m+1}(𝔄)`, so `ϑ` and `θ` agree on every
  commutator of `U^m(𝔄)` that lies in `H^m(β, 𝔄)`. The pairing of `simpleCharacterPairing`,
  applied to the stratum `S.atDepthZero` and the defining sequence `q.atDepthZero`, is the
  form `(x, y) ↦ θ⁅x, y⁆` on `J^m/H^m`, and it is nondegenerate. For `y ∈ J^m(β, 𝔄)` and
  `h ∈ H^m(β, 𝔄)` the pairing gives `⁅y, h⁆ ∈ H^m(β, 𝔄)` and `θ⁅y, h⁆ = 1`; since
  `y h y⁻¹ = ⁅y, h⁆ h`, the group `J^m(β, 𝔄)` normalizes `H^m(β, 𝔄)` and fixes `ϑ`.
  Nondegeneracy gives, for `x ∈ J^m(β, 𝔄) \ H^m(β, 𝔄)`, some `y ∈ J^m(β, 𝔄)` with
  `ϑ⁅x, y⁆ ≠ 1`.
* Intertwining inside `U^m(𝔄)`. Let `g ∈ U^m(𝔄)` intertwine `ϑ`. The restriction `θ'` of `θ` to
  `H^{m+1}(β, 𝔄)` lies in `C(𝔄, m, β)` (`simpleCharacters_restrict_forward`), and on
  `H^{m+1}(β, 𝔄) ⊆ U^{m+1}(𝔄)` the characters `ϑ` and `θ` agree, so `g` intertwines `θ'`.
  Then `mem_simpleJGroup_of_mem_unitFiltration_of_mem_intertwining` (module
  `SimpleCharacterUnitIntertwining`) gives `g ∈ J^m(β, 𝔄)`. Its hypotheses `m < n` and
  `m < simpleCriticalDepth` follow from `S.r = m` and the simplicity of `S`
  (`simpleCriticalDepth_gt_of_criticalExponent_lt`).

The vector containing `ϑ` is the one given by the hypothesis, and the eigenvector produced by
`exists_eigenvector_of_le` shows that `π` contains `χ`.

## Comparison with the source

Bushnell and Kutzko take `K` open and `χ` an irreducible representation of `K`. They pass
through the unique irreducible representation `η` of `J^m(β, 𝔄)` containing `ϑ`, induce it to
`U^m(𝔄)` and use Mackey's formula; Lemma (8.1.8) identifies the intertwining of `ϑ` inside
`U^m(𝔄)` with `J^m(β, 𝔄)`, via the lattice statement (8.1.9). The Lean proof uses a group-algebra
computation in place of `η` and Mackey's formula (`HeisenbergCharacterPropagation`), and an
induction along the defining sequence in place of (8.1.9) (`SimpleCharacterUnitIntertwining`).
