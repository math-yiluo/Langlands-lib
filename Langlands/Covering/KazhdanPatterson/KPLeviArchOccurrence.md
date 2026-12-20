# Archimedean occurrence and finite cyclic coefficients

`HasIrreducibleOccurrence` means that a complex representation contains a nonzero closed irreducible subrepresentation in the sense of `Langlands.Analysis.IsIrreducibleSubrepresentation`. This is the part of the conclusion of `Langlands.infiniteFactorOccurrence` that suffices for the cyclic coefficient condition of `KPLeviCyclicCoefficients`.

Suppose a group acts by norm-preserving linear maps on a complex Hilbert space. Fix a closed irreducible summand $W$ and a vector $v$ in it. For any bounded intertwiner $A$, orthogonal projection onto $W$ commutes with the group action. Hence the compression of $A$ to $W$ is an intertwiner of the restricted action. By `Langlands.Archimedean.exists_eq_scalar_of_unitary_commute` this compression is a scalar $a$ times the identity. Since $\rho(g)v$ lies in $W$, we have

$$\langle \rho(g)v,Av\rangle = a\langle \rho(g)v,v\rangle.$$

Thus `HasFiniteCyclicCoefficients.of_irreducible` uses the span of one function for all $A$. Choosing a nonzero vector of $W$ gives `HasIrreducibleOccurrence.exists_finite`.

For the infinite adelic points of a connected reductive group over a number field, `IsCentralizerFactor.infinite_occurrence` assumes that the image together with its centralizer generates the ambient group. It takes a nonzero irreducible unitary action of that ambient group whose restricted orbits are continuous. It converts the action to bounded operators, puts the commuting factors in the order needed for `Langlands.infiniteFactorOccurrence`, and applies that result to get `HasIrreducibleOccurrence` for the restriction.
