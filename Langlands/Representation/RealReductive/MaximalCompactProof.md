# Proof of maximal compactness of the Cartan fixed subgroup

The theorem `Langlands.RealReductive.maximalCompactStatement` proves the proposition
`Langlands.RealReductive.MaximalCompactStatement` at every pair of universes. For every
linear real reductive group `R : RealReductiveGroup 𝔸 G`, the Cartan fixed subgroup
`R.maximalCompact` is a maximal compact subgroup of `G`:
`Langlands.CompactIwasawa.IsMaximalCompact R.maximalCompact`. The proof adds no hypothesis.
The statement's binders are passed unchanged to
`Langlands.RealReductive.RealReductiveGroup.isMaximalCompact R`.

## The proof

The proof uses the module `Langlands.Representation.RealReductive.PolarFactors`. Let
`ρ = R.matrixRealization : G →* GL (Fin n) ℝ` be the realization of `G` by the left regular
representation of `𝔸` in a basis orthonormal for the symmetrized trace form of `†`. In
this realization `†` is the transpose.

- `ρ` is a closed embedding (`isClosedEmbedding_matrixRealization`).
- The inverse image of the orthogonal group under `ρ` is `R.maximalCompact`
  (`unitarySubgroup_matrixRealization`). The proof rewrites `R.maximalCompact` as
  `Langlands.Group.MatrixPolarCompact.unitarySubgroup ρ`.
- *Compactness:* `Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup` applies
  because `ρ` is a closed embedding.
- *Maximality:* `Langlands.Group.MatrixPolarCompact.compact_overgroup_eq` needs a continuous
  injective `ρ` and polar factors inside `G`: every `g` must be `k * a` with `k` in the
  unitary subgroup and `ρ a` positive semidefinite. `RealReductiveGroup.exists_polar`
  supplies these factors, with `ρ a` even positive definite. Given a compact subgroup
  `L ⊇ K` and `g = k a ∈ L`, the Library lemma notes that `a = k⁻¹ g ∈ L`. The image of `L`
  under `ρ` is compact, so all powers of the positive semidefinite matrix `ρ a` stay in a
  compact set. That forces all its eigenvalues to be `1`, so `ρ a = 1`, `a = 1` and
  `g = k`.

The polar factors come from Wallach's argument: the positive square root of `g† g` lies in
the hull because real powers stay in a polynomially defined group, and it lies in `G`
because the image of `G` is open in the hull. The page of `PolarFactors` describes both
steps.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988
  (`wallach-1988-real-reductive-groups-i`), 2.1.5, printed p. 44: `K₀ = G₀ ∩ O(n)` is
  compact, and the proof of the Lemma there writes `g = u exp X` with `u` orthogonal and
  `X` self-adjoint, inside `G₀`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., AMS, 2000
  (`borel-wallach-2000-continuous-cohomology-2nd-ed`), 0.3.3, printed p. 5: the fixed
  point set of a Cartan involution is a maximal compact subgroup.

Wallach does not state maximality in 2.1.5. The maximality argument here, from polar
factors and bounded powers of a positive definite matrix, is the one in
`Langlands.Group.MatrixPolarCompact.compact_overgroup_eq`. The statement's page
`Langlands/Representation/RealReductive/MaximalCompactStatement.md` compares the scope of
the statement with both sources: linear groups only, an algebra with involution in place
of matrices, and no connected-type hypothesis.
