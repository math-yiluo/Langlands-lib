# The distribution character on a compact-open Hecke corner

Module `Langlands.Representation.Character.CornerTrace`.

Let `G` be a locally compact totally disconnected Hausdorff group with Haar measure `μ`, `ρ` an
admissible representation of `G`, and `K` a compact open subgroup. The Hecke algebra
`Hecke.HeckeAlgebra.Corner μ K hK` consists of the `K`-bi-invariant locally constant compactly
supported functions, with convolution for `μ`; it acts on the finite-dimensional space
`fixedVectors ρ K` through `Hecke.cornerAction`.

- `cornerTestFunction μ K hK h` is the element `h` of the Hecke algebra as a test function in
  `SchwartzBruhat G`.
- `distribution_cornerTestFunction`: the distribution character `Character.distribution μ ρ hρ`
  at `h` is the trace of `cornerAction h` on `fixedVectors ρ K`.
- `distribution_cornerTestFunction_of_finrank_eq_one`: if `fixedVectors ρ K` has dimension `1`
  and every `h` acts on it as multiplication by `χ h`, the character at `h` is `χ h`.
- `distribution_cornerTestFunction_of_finrank_eq_zero`: if `fixedVectors ρ K` has dimension
  `0`, the character vanishes at every `h`.

## Proofs

The first theorem is `Character.distribution_eq_fixedVectors`, which computes the character of
a `K`-bi-invariant function on the fixed vectors, together with the definition of
`cornerAction` as the restriction of the integrated operator. The other two follow by computing
the trace of a scalar operator on a line and of the zero operator.
