# Elements annihilated by a power of `p` and a unique Sylow subgroup

Katz (1986), (1.3.1), p. 74, uses finite groups with a unique `p`-Sylow subgroup to define
special coverings. Let `p` be a natural number; no primality is assumed. In a group with a unique
Sylow `p`-subgroup, that subgroup is the set of elements annihilated by some power of `p` (the
`x` with `x ^ p ^ n = 1` for some `n`), so it is preserved by every automorphism. For a prime `p`
these are the elements of `p`-power order; for a general `p` they need not be (for `p = 4` the
group of order `2` is its own unique Sylow `4`-subgroup, and its nonidentity element has order
`2`). The module `Langlands.GroupTheory.UniqueSylowElements` records this in the form used for
monodromy groups, together with an elementary fact about powers modulo a normal subgroup. It
continues `Langlands.GroupTheory.UniqueSylow`.

## Statements

- `mem_sylow_iff_exists_pow_eq_one`: let `H` be a group with `Subsingleton (Sylow p H)` and `P` a
  Sylow `p`-subgroup of `H`. An element `x` of `H` lies in `P` exactly when `x ^ p ^ n = 1` for
  some natural number `n`.
- `exists_normal_subgroup_mem_iff_exists_pow`: let `Q` and `H` be subgroups of a group `G` such
  that `g * x * g⁻¹ ∈ H` for all `g ∈ Q` and `x ∈ H`, and suppose `Subsingleton (Sylow p H)`.
  There is a normal subgroup `N` of `Q` such that an element `x` of `Q` lies in `N` exactly when
  `x ∈ H` and `x ^ p ^ n = 1` for some `n` (both read in `G`).
- `mul_pow_mem_of_pow_mem`: let `V` be a normal subgroup of a group `G`, `v ∈ V` and `w ∈ G`. If
  `w ^ m ∈ V`, then `(v * w) ^ m ∈ V`.

## Proofs

- `mem_sylow_iff_exists_pow_eq_one`: a Sylow `p`-subgroup is a `p`-group (`IsPGroup`), which
  gives the forward direction. Conversely, if `x ^ p ^ n = 1`, every power `x ^ m` satisfies
  `(x ^ m) ^ p ^ n = 1`, so the cyclic subgroup `Subgroup.zpowers x` is a `p`-group; by
  `le_sylow_of_subsingleton` it is contained in `P`.
- `exists_normal_subgroup_mem_iff_exists_pow`: choose a Sylow `p`-subgroup `P` of `H` and let `N`
  be the preimage in `Q` of the image of `P` in `G`. By `mem_sylow_iff_exists_pow_eq_one`, the
  image of `P` in `G` consists of the `x ∈ H` with `x ^ p ^ n = 1` for some `n`. This description
  is invariant under conjugation by `g ∈ Q`: the conjugate stays in `H` by hypothesis, and
  `(g * x * g⁻¹) ^ p ^ n = g * x ^ p ^ n * g⁻¹ = 1`.
- `mul_pow_mem_of_pow_mem`: in the quotient `G ⧸ V` the classes of `v * w` and `w` agree, so the
  classes of their `m`-th powers agree, and the class of `w ^ m` is trivial.
