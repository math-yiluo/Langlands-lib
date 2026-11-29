# The scalar center of a determinant-twisted cover

For a central cocycle extension, commuting base points give a commutator
whose coefficient is the ratio of the cocycle and its transpose. When
one base point is central, `CentralTwoCocycle.centralCommutatorCharacter`
is a character on the full base group. The algebraic commutator identity
and centrality of the coefficient group give multiplicativity.

A central element projects to a scalar matrix. For a lift of a scalar,
the character is trivial on every transvection if the coefficients have
exponent dividing \(e\) and \(e\) is nonzero in the field. Indeed, each
transvection is the \(e\)-th power of the transvection with its parameter
divided by \(e\). The diagonal–transvection induction for invertible
matrices then reduces centrality to triviality on the diagonal torus.
`character_eq_one_of_diagonal` records that reduction for any character
into a commutative coefficient group killed by \(e\).

In the Kazhdan–Patterson diagonal pairing, testing one coordinate at a
time gives \(H(a^{r-1+2rc},b)\) for a scalar \(a\).
`cover_mem_center_iff_scalar_power` assumes the Hilbert-symbol radical
is the group of \(e\)-th powers and identifies the center with the full
preimage of scalar matrices for which \(a^{r-1+2rc}\) is such a power.
It takes the central cocycle and its exact torus restriction as inputs.

The Lean character evaluates the commutator
\(\widetilde z\,\widetilde g\,\widetilde z^{-1}\widetilde g^{-1}\)
for a central base point \(z\). Kazhdan and Patterson, *Metaplectic
forms*, §0.1, Proposition 0.1.1, printed p. 42 (PDF p. 9), use the
opposite order, so their character is the pointwise inverse and has
the same kernel. The Lean proof uses the power calculation on
transvections to pass from diagonal matrices to the full group.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
