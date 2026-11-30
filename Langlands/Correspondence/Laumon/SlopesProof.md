# Properties of the ℓ-adic slope decomposition

This module proves `SlopesExactStatement` of `Langlands.Correspondence.Laumon.Slopes`: the
theorem `slopesExact` has type `SlopesExactStatement.{u₁, u₂, u₃, u₄}`. It is obtained from the
first two clauses of `WildImageFiniteStatement`. The reduction
`slopesExactStatement_of_wildImageFinite` has type
`WildImageFiniteStatement.{u₁, u₂, u₃, u₄} → SlopesExactStatement.{u₁, u₂, u₃, u₄}`, and
`slopesExact` applies it to the proof `wildImageFinite` of
`Langlands.Correspondence.Laumon.WildImageFiniteProof`.
The mathematics is Laumon 1987, (2.1.2.3)–(2.1.2.5), p. 152, and the paragraph after
(2.1.2.6), p. 153. The summands `V_μ = slopeSummand f A μ` are those fixed by the `Slopes`
module: `V_0 = V^P` with `P` wild inertia, and for `μ > 0`, `V_μ = V^{G^{μ+}} ∩ I(G^μ)`, where
`I(S)` is `Representation.Coinvariants.ker`, the span of the vectors `g v - v` with `g ∈ S`.

## Results for one representation

The groups act on `V` through `f : H →* (Ω ≃ₐ[K] Ω)`.

- `upperPlusRamificationGroup_normal`: `G^{μ+}` is a normal subgroup, as the closure of a
  supremum of the normal subgroups `G^v` (`localAbsoluteUpperRamificationGroup_normal`).
- `slopeSummand_map_le`: an intertwiner `φ : A → B` maps `A_μ` into `B_μ`. Fixed vectors and
  the spans `I(S)` are carried into each other by intertwiners (`map_fixedVectors_le`,
  `map_coinvariantsKer_le` of `Langlands.Representation.FiniteImageSplitting`), and the image of
  an intersection lies in the intersection of the images.
- `apply_mem_slopeSummand`: every `V_μ` is stable under `H`. The preimages under `f` of `P`, of
  `G^μ` and of `G^{μ+}` are normal in `H`, and for a normal subgroup `S` the subspaces `V^S`
  and `I(S)` are `H`-stable (`apply_mem_fixedVectors`, `apply_mem_coinvariantsKer`).
- `slopeSummand_inf_fixedVectors_eq_bot`: if wild inertia acts on `V` with finite image, then
  `V_μ ∩ V^{G^μ} = 0` for `μ > 0`. Since `G^μ ≤ P` for `μ > 0`
  (`localAbsoluteUpperRamificationGroup_le_localWildInertia`), `G^μ` also acts with finite
  image. The coefficient field `PadicAlgCl ℓ` has characteristic zero, so averaging gives
  `V = V^{G^μ} ⊕ I(G^μ)` (`isCompl_fixedVectors_coinvariantsKer`), and `V_μ ⊆ I(G^μ)`.
- `forall_wild_trivial_iff_slopeSupport_subset`: if the summands form an internal direct sum,
  then `P` acts trivially exactly when every slope is `0`. If `P` acts trivially, so does
  `G^μ ≤ P` for `μ > 0`, hence `I(G^μ) = 0` and `V_μ = 0`; the summands with `μ < 0` are `0` by
  definition. Conversely, if `V_μ = 0` for `μ ≠ 0`, the direct sum gives `V^P = V_0 = V`.
- `slopeSummand_exact`: for a short exact sequence `0 → A → B → C → 0` of representations whose
  summands form internal direct sums, `i (A_μ) = B_μ ∩ range i`, `q (B_μ) = C_μ` and
  `dim B_μ = dim A_μ + dim C_μ`. This applies `map_eq_inf_range`, `map_eq_of_surjective` and
  `finrank_eq_add` of `Langlands.LinearAlgebra.InternalDecompositionExact` to the three
  decompositions, with `slopeSummand_map_le` for the compatibility of `i` and `q`.
- `ladicSwan_eq_add`: under the same hypotheses, and if `A` and `C` have finitely many slopes,
  `s(B) = s(A) + s(C)` for the Swan conductor `s(V) = Σ_μ μ · dim V_μ`
  (`finsum_mul_finrank_eq_add` with the weights `μ`).

## Assembly

`slopesExact_of_forall` states the conclusion of `SlopesExactStatement` for fixed `K`, `Ω`, `ℓ`,
`H` and `f`. Its hypothesis asks four facts of each continuous representation `A` with a finite
model: `A` has finitely many slopes, its summands form an internal direct sum, wild inertia
acts on it with finite image, and `finiteSlopeSummand f L A μ = slopeSummand f A μ` for every
finite Galois level `L` through which the action of wild inertia factors. The six clauses for
one representation, functoriality, and exactness with the additivity of `s` then come from
the results above. Functoriality holds for every intertwiner; it does not use continuity.

`slopesExactStatement_of_wildImageFinite` supplies the four facts. For each representation,
`WildImageFiniteStatement` gives a finite Galois level `L` through which wild inertia acts,
and the finiteness of the image of wild inertia. From such a level,
`Langlands.Correspondence.Laumon.SlopesFiniteLevel` proves that the slopes are finite
(`slopeSupport_finite`), that the summands form an internal direct sum
(`isInternal_slopeSummand`), and that the summands agree with those computed at the level
(`finiteSlopeSummand_eq_slopeSummand`). The third clause of `WildImageFiniteStatement`, that
some `G^u` with `u > 0` acts trivially, is not used.

`slopesExact` is `slopesExactStatement_of_wildImageFinite wildImageFinite`. The hypotheses of
`SlopesExactStatement` on the data (the prime `ℓ` is invertible in the residue field of `K`,
`f` is a topological embedding, and its image contains wild inertia) are those of
`WildImageFiniteStatement`, to which they are passed unchanged.
