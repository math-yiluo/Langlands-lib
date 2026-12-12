# Powers in principal congruence subgroups

The lemma `integralPrincipalCongruence_pow_succ` applies to an ideal `𝔭` in any commutative
ring with `p ∈ 𝔭`. If `h` lies in the principal congruence subgroup of level `𝔭^k` with `k ≥ 1`,
then `h^p` lies in that of level `𝔭^(k+1)`. Modulo `𝔭^(k+1)` the matrix `X = h − 1` satisfies `X² = 0`,
since `2k ≥ k + 1`, so `h^p ≡ 1 + p X`, and `p X ≡ 0` because `p ∈ 𝔭`.

[Cyclic induction and the Iwahori subgroup](CyclicInductionIwahoriContraction.md) uses this estimate to prove convergence to the identity.
