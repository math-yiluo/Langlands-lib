# Projecting a locally constant ratio along a wall

`Wall.polynomial_ratio` expresses a nonzero continuous function on a dense subset of a real height torus as a one-variable rational function. It assumes that the Laurent numerator along every sufficiently small tangent translate equals the translated denominator times the value of the function at the initial point. The denominator must be nonzero at every initial point.

For each point, both orbit sums are analytic in the tangent variable. The local identity thus holds throughout the tangent space. Independence of distinct characters, in the form `fiber_eq` from `WallLaurentProjection`, gives the identity separately on each group of equal frequencies. The lemma `project_local` cancels the same monomial from both sides. This argument does not require the projected denominator to be nonzero at the point in question.

Choose a frequency group whose denominator remains nonzero at one specified point of the dense set. The projected supports are contained in the cyclic group on the normal line. Shifting both supports by one common offset expresses the two Laurent sums as a common phase times ordinary polynomials.

If the denominator polynomial vanishes at a phase attained on the given set, the numerator vanishes there too. Cancel the corresponding linear factor from both polynomials. Its nonvanishing locus is dense by Laurent uniqueness, since it is nonzero at the specified point. Continuity gives the new identity throughout the given set. The denominator degree decreases, so this yields two polynomials with neither vanishing at a phase attained on the set.
