# Inducing data after restriction to the special Levi

This is the constituent form of the passage to the special group in the archimedean induction of AGIKMS §§1.2–1.3. It derives the relation between the exponents of the constituents, allowing a nontrivial action of the reflection on the split centre.

For a parabolic pair whose ambient parabolic contains the reflection, let $C$ be the two Levi charts, $D=\pi(\epsilon)$ and $e$ the action of the reflection on the split Lie algebra. `InducingDatum` records the split action with imaginary exponent and the unitarity, irreducibility and temperedness of the zero Levi coefficient. For an irreducible representation satisfying the two component tempered criterion, `Realized.inducing_cases` gives one of the following descriptions.

* The restriction itself supplies such a datum with $\xi\circ e=\xi$.
* There are orthogonal irreducible constituents on $V$ and $V^\perp$ with $D(V)=V^\perp$ and $D(V^\perp)=V$. Both give such data, with respective exponents $\xi$ and $\xi\circ e$. The two exponents may coincide.

In both descriptions the measure is the image of the measure on the zero group of the special Levi by `zeroEquiv`.

The proof first establishes uniqueness of a split exponent on a nonzero space by evaluating on a nonzero vector and differentiating the scalar characters along every line at zero. The conjugation rule for the split exponential gives $\pi(\exp X)D=D\pi(\exp(eX))$. In the first case, $D^2=1$ and uniqueness force invariance. In the second, applying the rule to vectors of $V$ and using surjectivity onto $V^\perp$ gives the second split action. The two cases come from the unitary index-two restriction theorem with inherited coefficient bounds. Restriction to the zero Levi and the split character calculation then give all fields of the data.
