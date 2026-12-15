# Isomorphisms of induced representations from holomorphic normalized operators

`nonempty_inducedEquiv_of_holomorphic` proves, assuming `NormalizedCocycleStatement`: let
`π` be a family of irreducible admissible blocks over a block shape `B`, `σ` a permutation of
the blocks and `s` a parameter. If `N(σ, π, ·)` is holomorphic at `s` and
`N(σ⁻¹, σπ, ·)` is holomorphic at `σs`, then `I(π, s)` and `I(σπ, σs)` are isomorphic.

The proof takes a regular normalized presentation of `N(σ, π, ·)` at `s` and its value `A`.
Permuting by `σ` and then by `σ⁻¹` returns the original shape, blocks and parameter
(`permutedShape_permutedShape_inv`), and `normalized_transport` moves holomorphy across this
identification. `normalizedValue_bijective_of_inverse_holomorphic`, which is where the
cocycle relation `N(σ⁻¹, σπ, σs) ∘ N(σ, π, s) = id` enters, shows that `A` is bijective.

The module also compares normalized products over block shapes of equal ranks that have the
same sizes after a cast: `blockShape_eq_of_size`, `functor_obj_heq` (heterogeneous
equality of the normalized products of families with the same blocks), and the transports
`nonempty_equiv_of_heq` and `isIrreducible_of_heq` of equivalences and irreducibility.

This is the operator-side step of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann.
Sci. ÉNS 22 (1989), §I.5, Lemma (ii), "⇐" (printed p. 613).
