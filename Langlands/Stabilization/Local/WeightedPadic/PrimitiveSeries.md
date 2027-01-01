# Recognizing a full induction

For a measured source Levi $L$ with source $Y$, `induce L` is the ordinary normalized induction on the actual point groups. `FullInduction` requires an equivalence of the ambient representation with the entire induction of an irreducible, unitarizable representation $\rho$ satisfying the normalized exponent condition. It also requires a linear equivalence $T$ on $\rho$ satisfying the twisted covariance equation for $Y$. The definition makes no choice of invariant form, scaling for $T$, or lattice coordinates.

## The section action

`sectionEquiv` identifies ordinary induction of the underlying representation of a tempered pair with the compact picture at parameter zero. The normalization and covariance comparisons come from `TemperedSectionEmbedding`. For an ordinary induced function, smoothness gives local constancy. Write a parabolic element as a Levi element times a radical element. Its projection is the given Levi element, and the closed half-character factors through this projection because the radical is unimodular. The equality `half_eq` gives precisely `inducingFactor` at zero. This defines an injective evaluation map to the section space.

For surjectivity, write a section as $R(0)v$ using the compact picture isomorphism. The converse covariance calculation applies with the identity on the inducing space, since the phase at zero equals one. The right stabilizer of $v$ contains an open subgroup by smoothness of the compact action. The translation equation in `Induces` makes the corresponding function right invariant there, so it belongs to smooth induction. Composing evaluation with $R(0)^{-1}$ gives the desired equivalence, again by the translation equation.

## From ordinary data to a series

`FullInduction.not_primitive` assumes the analytic exponent comparison, an admissible ambient character, irreducibility of the ambient pair, and strictly smaller Levi dimension. The exponent condition supplies admissibility of $\rho$. The restricted character has norm one. By Schur's lemma, a central point fixed under the twisting automorphism acts by a scalar. In the equation for $T$ this forces the character value there to be one. The invariant form normalization in `InductionGenerationSpan` rescales $T$ to an isometry. Irreducibility supplies finite length, and the analytic comparison gives temperedness on all irreducible subquotients. This packages the inducing datum as a tempered twisted pair.

Choose full lattice coordinates with `hasLatticeCoordinates` and use `twistedInduction` for the compact action. Its origin operator is bijective and has the required covariance. Compose the ordinary induction equivalence with `sectionEquiv`. Then `origin_scalar` gives the nonzero scalar allowed by `FromSeries`, contradicting primitivity.

## Reduction of finiteness

`primitiveFiniteness_of_full_induction` assumes the analytic comparison and the implication from `Confines` to `FullInduction` for discrete embeddings of irreducible tempered pairs with admissible ambient character. If a primitive pair had a nonrigid support, `smaller_levi` would give such a measured Levi of strictly smaller dimension. The preceding argument rules this out. Thus `primitiveFiniteness_of_rigidity` applies. The implication from the support stabilizer conditions to full induction remains a hypothesis of this reduction.
