# Proof of the central character of normalized induction

`normalizedInductionCentralCharacter` proves
`NormalizedInductionCentralCharacterStatement`. A central element of `G`
fixes the Lie algebra under the adjoint action. In particular it fixes the
split directions of the parabolic, so it belongs to the Levi. The Levi
projection `ParabolicPair.zeroLeviPart` is a homomorphism that fixes every
element of the zero Levi. It sends a central element of `G` to an element
that commutes with the zero Levi.

The character on `G`'s centre is the product of the inducing central
character composed with this projection and the character obtained by
exponentiating `ν + ρ` on the split coordinate. The proof uses the
additivity of the split coordinate and of `ν` and `ρ` to verify
multiplicativity of the exponential factor.

For a central element `z`, the smooth action evaluates the function at
`z⁻¹ * g = g * z⁻¹`. The covariance identity evaluates this as the inducing
operator at `z` applied to the function value at `g`. The formula for the
inducing operator and the zero-Levi central character give the desired
scalar. The operators agree on the dense image of the smooth vectors, so
`ParabolicPair.ext_of_normalizedInductionEmbed` gives equality on the Hilbert
space. This uses the induced picture in Knapp, *Representation Theory of
Semisimple Groups* (1986), Chapter VII, §1, printed p. 168.
