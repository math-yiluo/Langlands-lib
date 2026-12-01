# Haar transport with equal finite covolumes

`map_eq_of_equal_count_covolumes` concerns a topological group isomorphism
`e : G ≃ₜ* G'` and subgroups `Γ ≤ G`, `Γ' ≤ G'` with `e(Γ) = Γ'`. The target
group is locally compact, Hausdorff and second countable, and `Γ'` is discrete.
All groups, subgroups and left quotients carry Borel σ-algebras.

Let `μ` on `G` and `μ'` on `G'` be right invariant measures, finite on compact
sets and positive on nonempty open sets. Let `ν` on `Γ \ G` and `ν'` on
`Γ' \ G'` be quotient measures satisfying `IsCompatible` with `μ`, `μ'` and
the counting measures on `Γ`, `Γ'`. If `ν` has finite total mass and
`ν univ = ν' univ`, then `Measure.map e μ = μ'`.

## Proof

The isomorphism induces an isomorphism `Γ ≃ Γ'`, which carries counting
measure to counting measure, and a homeomorphism `Γ \ G ≃ Γ' \ G'`. By
`isCompatible_map_equiv` the images of `μ` and `ν` are compatible with the
counting measure on `Γ'`. By `exists_eq_smul_of_isMulRightInvariant` the
measure `μ'` is a positive multiple `a` of the image of `μ`, and
`IsCompatible.smul_eq_smul` gives `ν' = a •` (image of `ν`). The image of `ν`
has the total mass of `ν`, which is finite and nonzero, so equality of the
total masses forces `a = 1`.

This measure-theoretic step is derived in the Library; it is not quoted from
a source. Through it, matching rational centralizers with equal covolumes carry
associated Haar measures. This is used when the global orbital integrals at
corresponding rational elements of `GL_n` and of a division algebra are
compared, as in the trace comparison of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, 1984, §B.1.a
(printed p. 78).
