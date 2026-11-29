# Replacing a double coset representative

`IsDoubleCosetRepresentatives.replace`: let `q : Q → G` and `p : P → G` be homomorphisms of group
schemes over a number field `F`, and let `v` be a family of rational points of `G` indexed by `I`
with `IsDoubleCosetRepresentatives F q p v`: every element of the rational subgroup of `G(𝔸)` is
`x v_j y` with `x ∈ rationalImage F q` and `y ∈ rationalImage F p` for exactly one `j`. Let
`j₀ ∈ I` and let `n` be a rational point of `G` with `n = x₀ v_{j₀} y₀` in `G(𝔸)` for some
`x₀ ∈ rationalImage F q` and `y₀ ∈ rationalImage F p`. Then the family indexed by
`Unit ⊕ {j // j ≠ j₀}` that sends the extra index to `n` and `j` to `v_j` again satisfies
`IsDoubleCosetRepresentatives F q p`.

## Proof

Because `n = x₀ v_{j₀} y₀` and the two rational images are subgroups, an element `z` is of the form
`x n y` if and only if it is of the form `x v_{j₀} y`, with `x` and `y` in the respective rational
images. Given `z` in the rational subgroup, let `j` be its unique index for `v`. If `j = j₀`, the
new index is the extra one, by this equivalence; another new index `k ≠ j₀` whose double coset
contains `z` would contradict uniqueness of `j₀` for `v`. If `j ≠ j₀`, the new index is `j`; the
extra index is excluded because, by the equivalence, it would make `j₀` an index of `z` for `v`,
and another index `k ≠ j₀` equals `j` by uniqueness for `v`.
