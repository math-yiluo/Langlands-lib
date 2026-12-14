# Ordinary elementary expansions and spherical values

`BorelData.HasSphericalValue` says that at every principal series embedding the given scalar is the prescribed eigenvalue if there is a nonzero level-fixed vector, and zero otherwise. `NormComparison.OrdinaryExpansion` asks for a common Weyl-labelled formula on regular elementary tests whose spherical coefficients sum to this scalar. This connects the ordinary trace weights to the character interpolation argument for Labesse (1990), Proposition 9.

The proof uses principal series models, so the original representation space may lie in a different universe. A label gives an embedding by the inducing weight criterion. If the label is antidominant then separation forces the representation to be spherical. Two irreducible representations embedded at the same antidominant parameter are both isomorphic to the separated constituent, by the exclusion of the inducing weight for all other constituents.

The ordinary trace formula remains valid with any Weyl-labelled filtration for the same parameter and model. Indeed, the two sums compute the same Jacquet trace after multiplication by the nonzero half-modulus. Equivalence of representations transports the distribution to the original space.

In the spherical case choose an antidominant model and use the separated constituent's filtration, which contains the full absolute stabilizer. Every corresponding label gives the specified spherical value. The coefficient sum on the base orbit therefore returns that value. In the absence of a spherical vector, any nonzero coefficient would imply that its label is antidominant by reflection of absolute values under the norm. This would force a spherical vector, so all coefficients vanish.
