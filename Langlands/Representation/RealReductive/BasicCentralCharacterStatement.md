# Central characters of normalized induction

`BasicCentralCharacterStatement` states S8.4 for a linear real reductive
group of inner type. The centre of `G` lies in the Levi group of each
parabolic. Every central element `z` factors uniquely as `m exp H` with
`m` in the centre of the zero Levi `M` and `H` in the central split Lie
algebra, viewed inside the split part of the parabolic.

If `ωδ` is the central character of the inducing representation `δ` of
`M`, the action `P.normalizedInductionRep δ ν` on the induced Hilbert space
has central character `ω(z) = ωδ(m) exp(ν(H))`. The statement also gives this character on
every quotient of a closed invariant subspace of the induced representation.
In particular, the Hilbert composition factors inherit the same character.

The formula comes from the right covariance of induced functions in Knapp,
*Representation Theory of Semisimple Groups* (1986), §VII.1, equation (7.2),
printed p. 168. Since `H` is central, the roots vanish on it and the
normalizing shift contributes zero to the exponent. Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups* (2000), §0.2.7, printed p. 4, describes the central
character of irreducible representations.
