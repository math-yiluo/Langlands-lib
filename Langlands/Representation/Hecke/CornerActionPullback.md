# Corner actions along a topological group isomorphism

The module compares compact-open Hecke algebra actions (`Hecke.cornerAction`) on two groups
identified by an isomorphism of topological groups `d : G' ≃ₜ* G`. Let `ρ` be a representation
of `G` on `V` and `σ` a representation of `G'` on the same space with `σ g = ρ (d g)` for all
`g`.

## Results

- `isSmoothVector_of_pullback`: a vector smooth for `σ` is smooth for `ρ`. If `O` is an open
  subgroup of `G'` fixing `v`, then the open subgroup `d(O)` of `G` fixes `v`.
- `mem_fixedVectors_of_pullback`, `fixedVectorsPullbackTransfer` and
  `fixedVectorsPullbackTransfer_val`: let `K ≤ G` and `K' ≤ G'` be open subgroups with
  `d g ∈ K ↔ g ∈ K'` for all `g`. A vector of the smooth part of `σ` fixed by `K'` is a vector of
  the smooth part of `ρ` fixed by `K`. `fixedVectorsPullbackTransfer` is this map, which keeps the
  underlying vector of `V`.
- `cornerAction_pullback`: assume moreover that `K` and `K'` are compact, that `G` is locally
  compact and second countable, and that `μ'` and `μ` are Haar measures on `G'` and `G`. Let `a`
  be bi-`K'`-invariant and `h` bi-`K`-invariant test functions with `a g = h (d g)` for all `g`.
  Then for every `K'`-fixed smooth vector `y` of `σ`, the underlying vector of
  `cornerAction μ' (smoothPart σ) … a y` equals `c` times the underlying vector of
  `cornerAction μ (smoothPart ρ) … h y'`. Here `y'` is the transferred vector and
  `c = haarScalarFactor (μ'.map d) μ`. Because `d_* μ'` is a left Haar measure on `G`, this is the
  scalar with `d_* μ' = c μ`.

## Proof of `cornerAction_pullback`

Two vectors of `V` are equal when every linear functional `φ` takes the same value on them
(`Module.forall_dual_apply_eq_zero_iff`). The corner action of a bi-invariant function is the
integrated action of the function. Applied to `φ`, the integrated action is the integral of
`g ↦ a g · φ(σ g v)` against `μ'` (`integratedAction_dual`), and for `ρ` the integral of
`g ↦ h g · φ(ρ g v)` against `μ`. With `Φ g = h g · φ(ρ g v)`, the first integrand is `Φ ∘ d`,
because `a = h ∘ d` and `σ = ρ ∘ d`. The change of variables along the measurable equivalence
underlying `d` (`integral_map_equiv`) turns the first integral into the integral of `Φ` against
`d_* μ'`. Uniqueness of Haar measure (`isMulLeftInvariant_eq_smul`) gives `d_* μ' = c μ`, and
`integral_smul_nnreal_measure` extracts `c`.
