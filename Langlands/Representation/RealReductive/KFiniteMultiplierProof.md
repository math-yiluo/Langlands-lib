# The Casimir multiplier laws for K-finite distributions and test functions

`Langlands.RealReductive.kFiniteMultiplier` proves `KFiniteMultiplierStatement` for the supplied invariant form, adapted basis, automorphism and Haar measure. The statement takes the multiplier laws from Arthur 1983, III.4.2–4.4 and Labesse 1991, Proposition 4. The proof uses a wave equation and finite-dimensional coefficient separation. The two maps are `CasimirForm.casimirMultiplierDistributionAction` and `CasimirForm.casimirMultiplierTestAction`, also used in `KFiniteMultiplierLimitProof`.

## Construction and the action formula

Push the measure from the full subgroup to the group by `measureFromTop`. It is Haar, regular and invariant under right translations and inversion. Both constructions decompose the input using the compact Casimir on a finite-dimensional orbit span. On a component with compact Casimir eigenvalue $λ$, the wave average with shift $1-2λ$ gives the required full Casimir parameter. For distributions the construction convolves with the smooth kernel of this average. Finite propagation bounds the support of each regularized distribution by the Cartan tube of the profile radius, giving (M3).

For (M1), the integrated formulas of `CasimirMultiplierDistributionAction` and `CasimirMultiplierTestRepresentation` apply to each Harish-Chandra vector. They use the scalar wave equation for pairings against coefficients cut off outside a sufficiently large tube. The character gives the Casimir eigenvalue, so integrating against the even profile gives the required transform. The distribution formula uses the assumed distribution action value at the vector.

## Compatibility laws

For (M2), `eq_of_casimirCoefficient` reduces each equality to equality of integrals against finite-dimensional coefficients with scalar Casimir. Their eigenvalue is the value of the Casimir under some character of the center. All vectors in these representations are Harish-Chandra vectors. The single-vector pairing formulas therefore apply to any vector and functional, using `finiteDistributionAction` to supply distribution action values.

* Left convolution precomposes the functional with the distribution action. Right convolution applies that action to the vector. The product law for the distribution action now proves both distribution identities. For tests, applying the corresponding pairing formula to the given convolution relation gives the same transform factor on each side.
* The specified automorphism is involutive, so it preserves Haar measure. `CasimirDistributionTransport` identifies the transported action with the action in the pulled back representation and proves preservation of the scalar Casimir equation. The transform factor is unchanged, giving both transport identities.
* Left convolution by the enveloping Casimir acts on coefficients by the scalar $z$ of the representation. Subtracting $w$ times the function thus multiplies its pairing by $z-w$. The hypothesized relation of transforms at the associated character proves the two shift identities.

## Approximation

For (M4), `CasimirMultiplier.exists_normalized_shrinkingProfiles` gives one sequence normalized at the prescribed complex number. Its radii tend to zero. The weak convergence theorem in `CasimirMultiplierDistributionLimit` applies to every specified compact density and smooth probe. Finally `integral_measureFromTop` converts the resulting group integrals back to integrals on the full subgroup.
