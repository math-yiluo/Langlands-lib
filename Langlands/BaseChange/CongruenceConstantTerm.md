# The normalized constant term of a principal congruence indicator

Let `F` be a `p`-adic field with its canonical topology. `congruenceTest F n a` is the
characteristic function, as a Schwartz–Bruhat function, of the principal congruence subgroup
`K(a)` of `GL(n + 1, F)` (`Conductor.principalLevelSubgroup`). It consists of the elements `g`
of `GL(n + 1, 𝒪)` with `g - 1 ∈ ϖ^a M_{n+1}(𝒪)`. So `K(0) = GL(n + 1, 𝒪)`
(`Conductor.principalLevelSubgroup_zero`), and `K(a) = 1 + ϖ^a M_{n+1}(𝒪)` for `a > 0`.
`congruenceTest_apply` evaluates it as `1` on `K(a)` and `0` elsewhere.

Fix a standard block parabolic `P = MU` of `GL(t + 1, F)` with blocks of sizes `m i + 1`.
`leviEmbedding_mem_principalLevelSubgroup_iff` states that a block diagonal element lies in
`K(a)` exactly when each block lies in the principal congruence subgroup of level `a` of its
block. One direction is `HighlyRamified.leviProjection_mem_principalLevelSubgroup`. For the
other, the entries of a block diagonal element and of its inverse are the block entries or
zero.

`CongruenceConstantTermStatement` states the following for every level `a`. The normalized
constant term (`normalizedParabolicConstantTerm`) of the characteristic function of `K(a)` is
the Levi function `L ↦ c_a ∏ i, 1_{K_i(a)}(L i)`. Here `K_i(a)` is the principal congruence
subgroup of level `a` of block `i`. The constant `c_a` is the mass of the radical points of
`K(a)` for the radical Haar measure that gives the integral radical points mass one.
`congruenceConstantTerm` proves it.

The proof starts from the normal subgroup property. `K(a)` is normalized by the integral group
`K` (`Whittaker.SupercuspidalCoinvariantFinitenessProof.conj_mem_principalLevelSubgroup`), so
the integrand is invariant under conjugation by `K`, and the probability measure on `K`
integrates the average away. An element `L u` with `u` in the radical lies in `K(a)` exactly
when every block of `L` and `u` lie in `K(a)`. If `L u ∈ K(a)`, its Levi projection `L` has
blocks in the block congruence subgroups. Then `L ∈ K(a)` and `u = L⁻¹ (L u) ∈ K(a)`. The
radical integral therefore gives the product of the block indicators times `c_a`. When every
block is congruent, the half modulus is one, since the blocks are integral and have
determinants of absolute value one. Otherwise both sides vanish.

At a place where a cyclic extension splits, this constant term is the pullback of a multiple
of a symmetric tensor of block congruence indicators. It supplies matching tests at split
places where the cuspidal data ramify, as in Henniart–Herb, *Automorphic Induction for GL(n)*,
§7.8.
