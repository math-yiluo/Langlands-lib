# Exactness of compatible internal decompositions

Let `0 → A → B → C → 0` be a short exact sequence of vector spaces over a field `k`: `i : A → B`
injective, `q : B → C` surjective, `range i = ker q`. Let `WA`, `WB`, `WC` be families of
subspaces of `A`, `B`, `C` indexed by one type, with `i (WA μ) ≤ WB μ` and `q (WB μ) ≤ WC μ`.

- `map_eq_inf_range`: if `WA` spans `A` and `WB` is independent, then
  `i (WA μ) = WB μ ⊓ range i`. Here `i` need not be injective.
- `map_eq_of_surjective`: if `q` is surjective, `WB` spans `B` and `WC` is independent, then
  `q (WB μ) = WC μ`.
- `finrank_eq_add`: if moreover `B` is finite-dimensional, `WA` and `WB` span, and `WB` and
  `WC` are independent, then `dim WB μ = dim WA μ + dim WC μ`. This is rank–nullity for `q`
  restricted to `WB μ`: its image is `WC μ` and its kernel `WB μ ⊓ ker q = WB μ ⊓ range i` is
  the isomorphic image of `WA μ`.
- `finsum_mul_finrank_eq_add`: when the dimensions add for every `μ` and `WA`, `WC` have
  finitely many nonzero members, then for any weights `c μ` in a commutative semiring,
  `Σᶠ c μ · dim WB μ = Σᶠ c μ · dim WA μ + Σᶠ c μ · dim WC μ`.

The first two results share one argument (`exists_add_of_iSup_eq_top`, `map_iSup_ne_le`).
Split a source vector `x` as `x₁ + x₂`, with `x₁` in the `μ`-th member and `x₂` in the sum of
the others. If the image of `x` lies in the `μ`-th target member, so does the image of `x₂`.
That image also lies in the sum of the other target members, so it vanishes by independence.

For decompositions that are internal direct sums (`DirectSum.IsInternal`), both spanning and
independence hold. So in a short exact sequence of representations whose canonical
decompositions are preserved by the maps, the sequences `0 → WA μ → WB μ → WC μ → 0` are
exact.
