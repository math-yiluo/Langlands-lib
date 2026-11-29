# Laumon's Proposition (2.1.2.7) from the slope decomposition

`SwanOneTensorReductionStatement` is the implication from `SlopesExactStatement`,
`IrreducibleSingleSlopeStatement` (at the universe `0` of the carrier of `ladicCharacterLine`)
and `SlopeIntegralityStatement` to `SwanOneTensorStatement`, all in the universes
`u₁, u₂, u₃, u₄` of the fields, the group `H` and the carrier. The theorem
`swanOneTensor_of_slopes` proves it. The statement being reduced is Laumon 1987,
Proposition (2.1.2.7), pp. 153–154, in the Lean form described on the page of
`Langlands.Correspondence.Laumon.SlopeCalculus`.

Notation: `A` is the representation `V`, `B = FiniteRepresentation.twist χ A` is `V ⊗ L` on the
same carrier, `V_μ` and `B_μ` are their slope summands, `r₁ = dim V_1` and
`s₁ = Σ_μ μ · dim (B_μ ∩ V_1)`.

## Projections are intertwiners

`twist_commute_iff`: a linear endomorphism of the carrier commutes with `h` acting on `A` if and
only if it commutes with `h` acting on `B`, since the two actions differ by the nonzero scalar
`χ h`.

The projections of the slope decomposition of `B` onto its summands commute with the action of
`B`, because the summands are `H`-stable (`Langlands.InternalSum.projection_comm`), hence with
the action of `A`: they are intertwiners of `A`. So they preserve every `V_μ` when intertwiners
of `A` do (`map_projection_twist_le`). Symmetrically, the projections of the decomposition of
`A` preserve every `B_μ` (`map_projection_le_twist`). By
`Langlands.InternalSum.eq_iSup_inf_of_map_projection_le` and
`Langlands.InternalSum.finrank_eq_sum_inf`,

* `V_1` is the sum of the `V_1 ∩ B_ν`, and `dim V_1 = Σ_ν dim (V_1 ∩ B_ν)`;
* `dim B_1 = Σ_ν dim (B_1 ∩ V_ν)`.

No subrepresentation `V_1 ⊗ L` is formed: the decomposition of `V_1` along the slopes of `B` is
obtained from these projections.

## The combinatorial core

`swanOneTensor_of_decomposition` proves the conclusion of `SwanOneTensorStatement` for `A` and
`B` from the following hypotheses only: `χ` is trivial on the preimage of `G^{1+}` and
`χ h₀ ≠ 1` for some `h₀` with `f h₀ ∈ G^1`; the slope summands of `A` and of `B` form internal
direct sums of `H`-stable subspaces, preserved by intertwiners of `A`, respectively of `B`, and
zero outside a finite set `S` containing `1`; `B_1` has no nonzero vector fixed by `G^1`; and
`μ · dim W` is an integer for every inertia-stable subspace `W` of a slope summand `B_μ`.

1. *The four relations.* `V_μ ⊆ B_1` for `μ < 1` (`slopeSummand_le_twist`), `B_μ = V_μ` for
   `μ > 1` (`slopeSummand_twist_of_lt`), `B_μ ⊆ V_1` for `μ < 1` (`slopeSummand_twist_le`),
   and `V_1 ⊆ Σ_{μ ≤ 1} B_μ`, since `V_1` is the sum of the `V_1 ∩ B_ν`, and
   `V_1 ∩ B_ν = V_1 ∩ V_ν = 0` for `ν > 1`.
2. *The Swan conductor.* All sums are rewritten as finite sums over `S`. For `ν < 1`,
   `B_ν ∩ V_1 = B_ν` and `B_1 ∩ V_ν = V_ν`; for `ν > 1`, `B_ν = V_ν`, while `B_ν ∩ V_1` and
   `B_1 ∩ V_ν` are `0`. Hence `dim B_1 − dim (B_1 ∩ V_1) = Σ_{ν < 1} dim V_ν`, and
   `s(B) = Σ_ν ν · dim B_ν` splits as `s₁ + (dim B_1 − dim (B_1 ∩ V_1)) + Σ_{ν > 1} ν · dim V_ν`,
   which is Laumon's (i).
3. *The inequality.* `r₁ − s₁ = Σ_ν (1 − ν) · dim (V_1 ∩ B_ν)`; each term is nonnegative,
   because `V_1 ∩ B_ν = 0` for `ν > 1`. So `s₁ ≤ r₁`.
4. *Equality, forward.* If `s₁ = r₁`, every term vanishes, so `V_1 ∩ B_ν = 0` for `ν < 1`, and
   `V_1 ⊆ B_1`. Then `ε = 0` works: `V_1 ∩ B^{G^1} ⊆ B_1 ∩ B^{G^1} = 0`, and `0 < 1/r₁`
   because `V_1 ≠ 0`.
5. *Equality, converse.* Let `0 ≤ ε < 1/r₁` with `V_1 ∩ B^{G^{1−ε}} = 0`. For `ν < 1 − ε`
   (and `ν ≥ 0`; negative slope summands vanish), `B_ν` is fixed by `G^{ν+} ⊇ G^{1−ε}`, so
   `B_ν ∩ V_1 = 0`. For `1 − ε ≤ ν < 1`, the subspace `W = B_ν ∩ V_1` is stable under
   inertia (both `B_ν` and `V_1` are `H`-stable), so `ν · m` is an integer `n` for
   `m = dim W`. If `m > 0`, then `n < m` because `ν < 1`, and `n > m − 1` because
   `ν · m ≥ (1 − ε) m ≥ m − ε r₁ > m − 1` (using `m ≤ r₁` and `ε r₁ < 1`), which is impossible.
   So `B_ν ∩ V_1 = 0` for all `ν < 1`, every term of `r₁ − s₁` vanishes, and `s₁ = r₁`.

The integrality in step 5 is applied to the inertia-stable blocks `B_ν ∩ V_1`, as on the page of
`Langlands.Correspondence.Laumon.SlopeCalculus`, and not to simple modules under wild inertia
as in Laumon's proof, where `μ · r(W)` need not be an integer.

## Discharging the hypotheses

`swanOneTensor_of_slopes` derives the hypotheses of `swanOneTensor_of_decomposition` from the
three statements.

* Wild inertia lies in inertia (`localWildInertia_le_absoluteInertia`), which lies in the image
  of `f`, so `SlopesExactStatement` and `IrreducibleSingleSlopeStatement` apply.
* The line `ladicCharacterLine χ` is irreducible (`isIrreducible_ladicCharacterLine`), of
  rank one and Swan conductor `1`, so `IrreducibleSingleSlopeStatement` makes it its own
  slope-`1` summand. `ladicCharacterLine_break` then gives that `χ` is trivial on the preimage of
  `G^{1+}` and nontrivial at some element mapped into `G^1`.
* `B` is continuous and has a finite model (`isLadicContinuous_twist`,
  `isLadicDefinedOverFiniteExtension_twist`, with the continuity and the finite model of the
  line).
* `SlopesExactStatement`, applied to `A` and to `B`, gives the finiteness of the slope supports,
  the internal direct sums, their `H`-stability, the absence of `G^1`-fixed vectors in `B_1`,
  and the preservation of slope summands by intertwiners; `S` is the union of the two slope
  supports and `{1}`.
* `SlopeIntegralityStatement`, applied to `B`, gives the integrality of `μ · dim W` for
  inertia-stable `W ⊆ B_μ`.

## Declarations used

The module imports `Langlands.Algebra.InternalSumProjection` and
`Langlands.Correspondence.Laumon.SlopeSummandTwist`. It uses no declaration of
weil-conjectures. The theorem `swanOneTensor_of_slopes` depends only on `propext`,
`Classical.choice` and `Quot.sound`. The file does not prove `SlopesExactStatement`,
`IrreducibleSingleSlopeStatement` or `SlopeIntegralityStatement`, and so does not prove
`SwanOneTensorStatement` itself.
