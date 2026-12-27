# Induction from a complex Hilbert Levi representation

The Levi subgroup $M$ of a standard parabolic has a representation $\pi$ on a Hilbert space. The normalized induction in `Langlands.RealReductive` takes a representation of the zero Levi $M^0$ and an exponent on the split part. `SmoothModel.Component.onZero` restricts $\pi$ to $M^0$. The other input is a linear form $\xi$ satisfying `SmoothModel.Component.SplitAction` for $\pi$, so
$$
\pi(\exp X)v=\exp(\xi(X))v
$$
for all $X$ in the split part of the parabolic and all $v$. Such a form exists for irreducible unitary $\pi$ by `SmoothModel.Component.exists_splitAction` in `ArchimedeanComponentExponent`.

The point of the two results `IsBCLeviParameter.normalizedInduction` and `IsEvenLeviParameter.normalizedInduction` is to compute the parameter of this induction using the labelled dual Levi parameter of $\pi$. Each result assumes a coefficient identification stated in this module. The statements concern only the inducing representations and exponents. They make no assertion about dual groups or the parameter of the induced representation.

## The coefficient identifications

For a flag $P$ and the standard Borel $B$, `MatchesFlag` requires two things. The given $\xi$ must be the restriction of the Borel exponent $\nu$ to the split part of $P$. The restriction of $\pi$ to $M^0$ must be unitarily equivalent to `flagLeviSeries` for the Borel coefficient and $\nu$. This inner series is normalized induction on $M^0$ from the parabolic induced by $B$, with the remaining part of $\nu$. See `ComplexClassicalStages` for the two restrictions and their normalization.

The following are propositions, stated here without proof.

* `BCLeviCoefficientStatement b c` uses a standard flag of cuts $c$ in rank $n$ for $\mathrm{Sp}_{2n}$ or $\mathrm{SO}_{2n+1}$. Its residual rank is $n-\mathrm{last}(c)$.
* `EvenLeviCoefficientStatement c` uses the widened cuts of `ArchimedeanComplexEvenAssembly` for $\mathrm{SO}_{2m+2}$. The cuts $c$ lie in rank $m$. The residual group has rank $m-\mathrm{last}(c)+1$, including the plane. `middleCharacter` transfers that tuple to the middle coordinates of the widened flag. This statement concerns positive residual rank.

In both statements take any irreducible unitary $\pi$ of the full Levi subgroup and any $\xi$ satisfying the displayed action. Assume an `IsHilbertBlockModel` for $\pi$ along the specified Levi isomorphism. This presents $\pi$ as a completed tensor product of irreducible unitary tempered general linear factors $\tau_k$ and an irreducible unitary tempered residual factor $\sigma$. For each block assume `IsGLCharacterParameter` with tuple $\chi_k$. This uses the bounded general linear parameter of the Hilbert representation, defined via infinitesimal equivalence in `ArchimedeanGLFactorParameters`. Assume that $\sigma$ is unitarily equivalent to the normalized residual principal series for unitary character data $\delta$.

For every tuple of complex character data $d$ with characters obtained by concatenating the $\chi_k$ and the characters of $\delta$, the assertion is `MatchesFlag` for the corresponding Borel coefficient and exponent. It imposes no distinctness condition on the characters. The factors and $\pi$ have the same arbitrary Hilbert space universe, as in the two labelled parameter relations.

These formulations isolate the representation-theoretic comparison between the product model in `ArchimedeanComplexLeviAssembly` and `ArchimedeanComplexEvenAssembly` and the inner series of `ComplexClassicalStages`. The expected comparison uses the unitary principal series realization of the general linear factors and the product of compact pictures. Restricting the diagonal characters to the split part gives the outer exponent, with the factor of two in `bcExponent` and `evenExponent` coming from $|z|_{\mathbb C}=z\bar z$. The remaining characters give the coefficient on $M^0$. In particular, identifying the Hilbert realization of each general linear factor from its parameter is part of the analytic content of these statements.

## Proof of the implications

`IsUnitaryEquivalent.normalizedInduction` applies to any parabolic pair in the real reductive model. For an intertwining linear isometric equivalence $e$ on coefficients, `ParabolicPair.normalizedInductionMap` in `InductionOrthogonalSum` gives the intertwiner on the induced spaces. It acts almost everywhere on the compact picture by postcomposition with $e$. Postcomposition with $e^{-1}$ supplies a preimage of each target vector. Integrating the pointwise inner product identity makes the surjective map an isometric equivalence. `MatchesFlag.induce` substitutes the outer exponent and applies this result.

`exists_assembledData` extracts for each block a list of complex character data from `IsGLCharacterParameter`. Choosing those lists and using `cellOf` on the block coordinates gives one tuple $d$. On the remaining coordinates the construction uses the supplied residual data. Equality with `assembleCharacter` follows coordinate by coordinate.

Now take an irreducible unitary $\pi$, a split exponent as above and a labelled parameter $\varphi$ in the respective Levi relation. Unpacking that relation supplies the factors and the residual principal series realization. With $d$ just constructed, the appropriate coefficient statement and `MatchesFlag.induce` identify the induction of $\pi$ with the iterated induction for $d$. The isometries `bcCutInduction_equivalent` and `evenCutInduction_equivalent` identify this in turn with the ambient normalized principal series. Unitarity of the assembled tuple follows from the block and residual unitarity results.

Finally `bcLeviWeil_conjugate` or `evenLeviWeil_conjugate` supplies one conjugacy between the diagonal parameter of $d$ and the composite of $\varphi$ with `leviEmbedding` or `widenedEvenLeviEmbedding`. The even case keeps the conjugator in the special orthogonal group. This proves the respective parameter predicate for the induced representation. Continuity and boundedness follow from that predicate. The proof requires neither irreducibility of the induced representation nor an independence-of-presentation theorem.
