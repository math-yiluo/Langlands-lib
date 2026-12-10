# Induction along a compact interval

Module `Langlands.Analysis.SeveralComplex.CartanCube.IntervalInduction`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

## Results

- `interval_induction`. Let `a ≤ b` and let `P : ℝ → ℝ → Prop` satisfy
  - (local) for every `t ∈ [a, b]` there is `δ > 0` with `P u v` whenever
    `a ≤ u ≤ v ≤ b` and `t - δ < u`, `v < t + δ`;
  - (transitive) `P u v` and `P v w` give `P u w` for `a ≤ u ≤ v ≤ w ≤ b`.

  Then `P a b`.

It is used to cut a cube into finitely many slabs along one coordinate: properties that hold on
thin slabs and are preserved by gluing two adjacent slabs hold on the whole cube.

## Proofs

Let `S` be the set of `x ∈ [a, b]` with `x = a` or `P a x`, and `c = sup S`. The local hypothesis
at `c` gives `δ`; choose `x ∈ S` with `c - δ < x ≤ c` and put `v = min (c + δ/2) b`. The local
hypothesis gives `P x v`, hence `P a v` (directly if `x = a`, by transitivity otherwise). So
`v ∈ S` and `v ≤ c`, which excludes `v = c + δ/2`; therefore `v = b` and `P a b`.
