# A criterion for a unique Sylow subgroup

The module `Langlands.GroupTheory.SylowPowerCriterion` characterizes groups with a unique Sylow
`p`-subgroup by exponents, for a prime `p`. It is elementary finite group theory and follows no
particular source.

## Results

- `mem_of_pow_mem_of_coprime`: if `y ^ p ^ k = 1`, `m` is prime to `p` and `y ^ m ∈ Q`, then
  `y ∈ Q`. The order of `y` is a power of `p`, so `m` is invertible modulo it
  (`exists_pow_eq_self_of_coprime`) and `y` is a power of `y ^ m`.
- `sylow_eq_of_forall_pow_mem`: if `Q` is a `p`-subgroup of `M` and every `x : M` has a power
  `x ^ m ∈ Q` with `m` prime to `p`, then every Sylow `p`-subgroup `S` of `M` equals `Q`. Every
  element of `S` has `p`-power order, so it lies in `Q` by the previous lemma; maximality of `S`
  among `p`-subgroups (`Sylow.is_maximal'`) gives equality.
- `subsingleton_sylow_of_forall_pow_mem`: under the same hypotheses `M` has at most one Sylow
  `p`-subgroup (`Subsingleton (Sylow p M)`). The hypotheses do not require `M` to be finite.
- `exists_pow_mem_of_subsingleton_sylow`: conversely, a finite group `M` with a unique Sylow
  `p`-subgroup `S` has `m` prime to `p` and `j` with `g ^ m ∈ S` for every `g` and
  `g ^ p ^ j = 1` for every `g ∈ S`. The subgroup `S` is normal (`Sylow.normal_of_subsingleton`);
  `m` is its index, prime to `p` by `Sylow.not_dvd_index`, and `g ^ m ∈ S` by
  `Subgroup.pow_index_mem`; `p ^ j` is its order (`IsPGroup.iff_card`).

## Permutation images (section `Action`)

Let a group `H` act on a set `α`, let `G ≤ H`, and write `M` for the image of `G` under
`MulAction.toPermHom H α` in the permutations of `α`.

- `exists_pow_mem_of_subsingleton_sylow_map`: if `α` is finite and `M` has a unique Sylow
  `p`-subgroup, then for a homomorphism `ρ : Γ →* H` and a subgroup `I ≤ Γ` with `ρ y ∈ G` for
  `y ∈ I` there are a subgroup `P ≤ Γ`, `m` prime to `p` and `j` with `y ^ m ∈ P` for `y ∈ I`
  and `ρ (y ^ p ^ j)` acting trivially on `α` for `y ∈ P`. Here `P` is the preimage, under the
  composite of `ρ` with `MulAction.toPermHom`, of the Sylow subgroup of `M` (seen in the
  permutations of `α`), and `m`, `j` are the exponents of `exists_pow_mem_of_subsingleton_sylow`
  for `M`.
- `subsingleton_sylow_map_of_forall_pow_mem`: if `Q` is a subgroup of `G` with `g ^ m ∈ Q` for
  every `g : G` (`m` prime to `p`) and `g ^ p ^ j` acting trivially on `α` for `g ∈ Q`, then `M`
  has at most one Sylow `p`-subgroup. The image of `Q` in `M` is a `p`-subgroup absorbing the
  `m`-th powers, so `subsingleton_sylow_of_forall_pow_mem` applies.
