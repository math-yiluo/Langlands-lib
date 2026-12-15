# Occurrence of fine compact labels in the inducing principal series

Let $Q$ be the theta-stable parabolic for a Vogan character and $P$ the
associated minimal pair in its real Levi $L$. Write $K_L$ for the maximal
compact of $L$. Given any `IsInducingPrincipalSeriesDecomposition` with
whole module $W$ and summands $Y_a$, the theorem
`VoganCharacterData.IsFineCompactLabel.occursIn_inducing` shows that
each fine compact label occurs in $W$ and in some $Y_a$. It gives an
existence assertion without a multiplicity bound.

The argument is the construction direction of compact Frobenius reciprocity
for a character line. For a compact type $\mu$, let $x\ne0$ transform by
the inducing character $\delta$ on the compact part $B$ of the zero Levi.
Choose a linear functional $\ell$ with $\ell(x)=1$. The compact module
axioms give continuity of the coefficients $k\mapsto\ell(\mu(k^{-1})y)$.
`VoganCompactType.averagedCoefficient` projects them to covariant functions
by normalized Haar averaging. The resulting function is

$$
 k\longmapsto\int_B\delta(m)\ell(\mu((km)^{-1})y)\,dm.
$$

The function for $y=x$ has value one at the identity. Continuous functions
inject into the Haar $L^2$ space here, so `characterInductionMap` is nonzero.
Left translation gives equivariance under $K_L$ for every split exponent.

The character line is irreducible and unitary since the minimal zero Levi
is compact. Its normalized induction is admissible by `InductionFrobenius`.
The image of the compact type consists of compact-finite vectors by finite
dimensionality, hence of smooth vectors by `AdmissibleKFiniteSmooth`.
The isometry in `IsNormalizedInduction` intertwines on the whole space by
density of the embedded smooth sections. Transport through this isometry
and the given Harish-Chandra model gives occurrence in $W$. Finally the
compact intertwiner equivalence in `VoganDirectSumLabels` sends a nonzero
intertwiner to a family with some nonzero component.
