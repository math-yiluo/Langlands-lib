# Root hyperplanes in good characteristic

`Langlands.Ngo.toralRootPrime` proves `ToralRootPrimeStatement`. This is a
factorization step on the toral space for the split discriminant of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §1.10, Lemma 1.10.1,
printed p. 20. The proof works directly with the integral root pairing and
the height bound of §1.1, p. 8.

Both assertions quantify over a root $i$. Its existence implies that the
base has a simple root, of height one. Thus `coxeterBound` is at least two,
and the field characteristic is zero or greater than four. The images of
the integers from one through four are therefore nonzero. The argument
requires no bound for an empty root system.

Write $v_i=1\otimes\alpha_i$ and $f_i$ for the linear form on the extended
character lattice induced by the corresponding coroot. Since $f_i(v_i)=2$,
`exists_basis_of_pairing_ne_zero` gives a basis containing $v_i$. Under
`SymmetricAlgebra.equivMvPolynomial` the associated degree-one generator
becomes a variable, so it is prime by `MvPolynomial.X_prime`.

Suppose that this generator divides the one for $j$. Evaluate the symmetric
algebra at the linear functional
$2 f_j-\langle\alpha_i,\alpha_j^\vee\rangle f_i$. It vanishes on $v_i$,
so divisibility implies that it vanishes on $v_j$ as well. Its value there is
the image of

$$
4-\langle\alpha_i,\alpha_j^\vee\rangle
  \langle\alpha_j,\alpha_i^\vee\rangle.
$$

The product of pairings is the Coxeter weight, an integer from zero to
four by `RootPairing.coxeterWeightIn_mem_set_of_isCrystallographic`.
The characteristic bound forces this weight to equal four. By
`RootPairing.linearIndependent_iff_coxeterWeightIn_ne_four`, the two
integral roots are dependent. Reducedness makes them equal or opposite.
Conversely, equal roots have the same index by injectivity, and opposite
roots give negatives of one another in the symmetric algebra. In either
case the asserted divisibility holds.
