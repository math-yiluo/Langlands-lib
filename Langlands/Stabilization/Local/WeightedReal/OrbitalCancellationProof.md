# Proof of the vanishing of orbital integrals by cancellation over the components

The module `Langlands.Stabilization.Local.WeightedReal.OrbitalCancellationProof`
proves `OrbitalCancellationStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalCancellation`) as the
theorem `orbitalCancellation B p h m ω`. It uses the Library's theorem
`SimultaneousTransfer.orbitalCharacter`, which proves
`OrbitalCharacterStatement`: conjugating the point by `g`, with a measure
preserving isomorphism `a ↦ g⁻¹ a g` of the centralizer subgroups,
multiplies the orbital integral by `ω(g)⁻¹`.

## Auxiliary results

- `subgroupConj H z hz hz'`: for `z` such that `z⁻¹ H z ⊆ H` and
  `z H z⁻¹ ⊆ H`, the map `a ↦ z⁻¹ a z` as an automorphism `H ≃ₜ* H` of
  topological groups. `subgroupConj_iterate` computes its `k`-th iterate
  as `a ↦ (z^k)⁻¹ a z^k`.
- `measurePreserving_of_iterate_inner`: on a locally compact, second
  countable group, let `μ` be a Haar measure that is also right invariant,
  and let `e` be a topological group automorphism whose `k`-th iterate,
  `k ≠ 0`, is the inner automorphism `a ↦ n⁻¹ a n`. Then `e` preserves `μ`.
  Proof: `μ.map e` is a Haar measure, so `μ.map e = c • μ` with
  `c = haarScalarFactor (μ.map e) μ` (`Measure.isMulLeftInvariant_eq_smul`).
  By induction `μ.map e^[j] = c^j • μ`. The inner automorphism preserves
  `μ` by left and right invariance (`map_mul_left_eq_self`,
  `map_mul_right_eq_self`), so `c^k • μ = μ`. Evaluating on a compact
  neighbourhood `K` of `1`, with `0 < μ K < ∞`, gives `c^k = 1`, and
  `c ≥ 0` gives `c = 1`.
- `orbital_congr_point`: the orbital integral at a point `q` with `q = p`
  equals the one at `p`, for the same subgroup and orbit measure.

## Proof

Let `Z = B.centralizer p`, and assume `H.subgroupOf Z` is normal of finite
index in `Z` and `ω` is nontrivial on `Z`.

1. If `ω` is nontrivial on `H`, the integrand `weightedOrbit` is zero by
   definition, so the orbital integral is zero.
2. Otherwise choose `z ∈ Z` with `ω(z) ≠ 1`. Normality gives
   `y⁻¹ H y ⊆ H` for every `y ∈ Z`, applied to `z` and `z⁻¹`, so
   `e = subgroupConj H z` is defined.
3. Let `k` be the index of `H.subgroupOf Z` in `Z`; it is nonzero, and
   `z^k ∈ H` (`Subgroup.pow_index_mem`). The subgroup `H` is closed
   (`m.closed`), hence locally compact, and second countable. The `k`-th
   iterate of `e` is conjugation by `z^k ∈ H`, and `m.dh` is a Haar measure
   that is also right invariant (`OrbitMeasure` contains both), so
   `measurePreserving_of_iterate_inner` shows that `e` preserves `m.dh`.
4. Since `B.conj z p = p`, `orbitalCharacter` applied to `g = z`, the same
   subgroup `H` and orbit measure `m` at both points, and `e`, gives
   `O = ω(z)⁻¹ · O` for `O = orbital B p h m ω f` (after
   `orbital_congr_point`). As `ω(z)⁻¹ ≠ 1`, `(ω(z)⁻¹ - 1) · O = 0` forces
   `O = 0`.
