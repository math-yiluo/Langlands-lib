# Restriction of a root datum valuation along the identity of its torus

The module `RootValueTorusRestriction` attaches to a root datum valuation `φ` of an inclusion
`i : T → G` of a split torus, and to a homomorphism `a : A → T` of split tori, the canonical
lower root function family `torusRestrictedRootFunctionFamily hT hA hE hφ a`. Its values on a
character `α` and a root group point `g` are defined through the depth subgroups attached to the
indivisible roots in the semigroup of positive multiples of `α` pulled back along `a`. This
module computes the family for `a = 𝟙 T`.

## Statements

- `semigroupIndivisibleRoots_cyclicTail_id`: for a split torus `T` and a root `α` of `i`, the
  indivisible roots among the positive multiples `n • α` (`n ≥ 1`), pulled back along `𝟙 T`,
  form the singleton `{α}`.
- `torusRestrictedRootFunctionFamily_id`: for a split torus `T`, opposite factor pairs `hE`
  and a root datum valuation `hφ : IsRootDatumValuation i φ`,

  `torusRestrictedRootFunctionFamily hT hT hE hφ (𝟙 T) = φ`.

## Proofs

For the first statement, the character lattice of a split torus is torsion free
(`IsSplitTorus.character_toRat_injective`). A multiple `n • α` with `n > 1` is not indivisible,
because it is the `n`-th multiple of the root `α`. Conversely `α` is indivisible: if
`α = m • (n • α)` with `m > 1` and `n ≥ 1`, then `(m n - 1) • α = 0` with `m n - 1 ≠ 0`, which
contradicts `α ≠ 0` in a torsion-free group.

For the second statement, the two families are compared pointwise. At a character that is
not a root, at a point outside the root group, and at `g = 1`, both sides are `⊤`
(`torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots`,
`torusRestrictedRootFunctionFamily_eq_top_of_not_mem`, `torusRestrictedRootFunctionFamily_one`
and the corresponding properties of a root datum valuation). At a root `α` and a nontrivial root group point `g`, both values are finite real
numbers. The real numbers below the restricted value are characterized by
`le_torusRestrictedRootFunctionFamily_iff` through membership in the restricted depth
subgroup. By `mem_torusRestrictedRootDepthSubgroup_iff_coordinate_bounds`, applied with the
single coordinate `α` given by the first statement, that membership says `r ≤ φ α g`. So the
two values have the same lower bounds and are equal.
