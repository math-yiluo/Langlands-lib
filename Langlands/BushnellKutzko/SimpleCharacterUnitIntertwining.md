# Intertwining of a simple character inside `U^m(𝔄)`

This module proves the inclusion `I_G(θ) ∩ U^m(𝔄) ⊆ J^m(β, 𝔄)` for a simple character
`θ ∈ C(𝔄, m, β)`. Bushnell–Kutzko (1993), *The admissible dual of GL(N) via compact open
subgroups* (registered source `bushnell-kutzko-1993-admissible-dual-gln`), prove it in the
course of Lemma (8.1.8), printed pp. 270–271 (PDF pp. 282–283), where it is reduced to the
lattice inclusion (8.1.9). The Lean proof follows a different route, by induction along the
defining sequence and using the Library's form of (3.3.2).

## Main result

`mem_simpleJGroup_of_mem_unitFiltration_of_mem_intertwining`: let `[𝔄, n, 0, β]` be a simple
stratum `S` with `S.r = 0` and defining sequence `q`, let `m < n` with `m` below the critical
depth `simpleCriticalDepth S.chain S.b` (that is, `m < -k₀(β, 𝔄)` when `β` is not scalar), and
let `θ ∈ C(𝔄, m, β)` be a simple character of `H^{m+1}(β, 𝔄)`. If `g ∈ U^m(𝔄)` lies in
`characterSelfIntertwining θ`, then `g ∈ J^m(β, 𝔄)`.

## Proof

Strong induction on the number of steps of the defining sequence.

* If `F[β] = F`, then every `g ∈ U^m(𝔄)` commutes with `β`, so `g − 1 ∈ 𝔅_β ⊆ 𝔍(β, 𝔄)` and
  `g ∈ J^m(β, 𝔄)`.
* Otherwise let `r = -k₀(β, 𝔄)`, so `m < r`. If `m ≤ ⌊r/2⌋`, the Library's form of (3.3.2)
  (`simpleCharacterSelfIntertwining` together with
  `simpleCharacterIntertwiningFactor_eq_cutoffJ_of_le`) writes `g = x b y` with
  `x, y ∈ J^t(β, 𝔄)`, `t = ⌊(r+1)/2⌋ ≥ m`, and `b ∈ B^×`. Then `b ∈ U^m(𝔄)` commutes with `β`,
  so `b ∈ J^m(β, 𝔄)` as in the scalar case, and `g ∈ J^m(β, 𝔄)`.
* If `m > ⌊r/2⌋` and the defining sequence has no further step, then `n = r`
  (`level_eq_of_terminal_of_criticalExponent_eq`) and `𝔍^m(β, 𝔄) = 𝔓^m` above the cutoff, so
  `g ∈ J^m(β, 𝔄)` directly.
* If `m > ⌊r/2⌋` and the sequence continues with `γ`, then `exists_simpleCharacterSuffix`
  gives a simple stratum `[𝔄, n, 0, γ]` with a shorter defining sequence, the equalities
  `H^{m+1}(β, 𝔄) = H^{m+1}(γ, 𝔄)` and `J^m(β, 𝔄) = J^m(γ, 𝔄)`, and `β − γ ∈ 𝔓^{-r}`.
  The definition of `C(𝔄, m, β)` writes `θ = θ₀ ψ_{β−γ}` with `θ₀ ∈ C(𝔄, m, γ)`
  (`simpleCharacters_high_twist`). Since `2m ≥ r`, the character `ψ_{β−γ}` of `U^{m+1}(𝔄)` is
  invariant under conjugation by `U^m(𝔄)` (`elementCharacter_conj_eq_of_depth`), so `g` also
  intertwines `θ₀`, and the induction hypothesis gives `g ∈ J^m(γ, 𝔄) = J^m(β, 𝔄)`.

## Auxiliary results

* `centralizerLattice_le_simpleJLattice`: `𝔅_β = 𝔄 ∩ B ⊆ 𝔍(β, 𝔄)`.
* `mem_simpleJGroup_of_sub_one_mem`: an element `g ∈ U^m(𝔄)` with `g − 1 ∈ 𝔍(β, 𝔄)` lies in
  `J^m(β, 𝔄)`.
* `sub_one_mem_centralizerLattice`: an element of `U^m(𝔄)` commuting with `β` differs from `1`
  by an element of `𝔅_β`.
* `simpleCharacters_high_twist`: for `⌊r/2⌋ ≤ m < r` and a defining-sequence tail `γ :: tail`,
  a character in `C(𝔄, m, β)` agrees on `H^{m+1}(β, 𝔄)` with `θ₀ ψ_{β−γ}` for some
  `θ₀ ∈ C(𝔄, m, γ)`. This is the defining clause of `simpleCharacters` (BK93 (3.2.3)).
