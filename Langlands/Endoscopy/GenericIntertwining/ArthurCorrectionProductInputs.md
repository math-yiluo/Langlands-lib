# Unramified twists and the central character in the Tits product formula

The central character hypothesis in [`classicalProduct`](ClassicalProductProof.md)
concerns the action of `y(-1)` for split central cocharacters `y`. To apply it to
the representation at a parameter `s`, it suffices to know this action before
twisting. The following two facts follow from the definition of
[`unramifiedTwist`](UnramifiedTwist.md) and the homomorphism
[`Frame.eval`](../Classical/TitsProduct.md).

For `H : M →* Multiplicative (ι → ℤ)` and `m² = 1`, the homomorphism law gives
`2 • toAdd (H m) = 0`. Each coordinate is an integer killed by two and therefore
vanishes. Thus the exponent of the unramified character at `m` vanishes for every
parameter `s`. The lemma `unramifiedCharacter_eq_one_of_sq_eq_one` concludes
that the character takes the value `1`.

For any realization `h` of the Levi level, `Frame.eval h y` sends `-1` to an
element `m` satisfying `m² = 1`. By the first lemma the scalar multiplying `π(m)`
in the twist is `1`. The lemma `unramifiedTwist_eval_neg_one` gives the resulting
equality of the twisted and untwisted actions on each vector.
