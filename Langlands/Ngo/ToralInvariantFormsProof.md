# Invariant one-forms by Cramer's rule

`toralInvariantForms_basis` proves `ToralInvariantFormsStatement` by applying
`toralInvariantForms_basis_of_rootPrime_jacobian` to `toralRootPrime` and
`toralJacobian`. For a finite reduced based root datum on finite free
lattices over a field satisfying `GoodCharacteristic k b`
and a family of basic invariants $F$, it constructs a basis of the fixed
one-forms over $C=S^W$ whose underlying forms are the $dF_i$. Here $S$
is the symmetric algebra on the full character space. The proof is a
polynomial calculation using the characteristic bound and full root
product $D$ of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §1.1, p. 8 and §1.10, p. 20.

Choose an integral basis of the character lattice and extend scalars
twice to get coordinates on the forms. Let $A$ have the $dF_i$ as its
rows. By `toralDifferential_spec`, these rows are fixed and their
coordinates become the partial derivatives in polynomial coordinates.
Thus `ToralGenerators.map_det_differential` identifies $\det A$ in those
coordinates with the Jacobian. `ToralGenerators.det_differential_sq`
transports the squared Jacobian formula back to $S$, giving
$(\det A)^2=uD$ for a unit $u$. Each root factor is prime, so $D$ and
$\det A$ are nonzero, also when the root product is empty.

The criterion `toralInvariantForms_basis_of_det` applies to any fixed
rows with nonzero determinant whose square divides $D$, provided $D$
divides the square of every fixed row determinant. The last condition
follows from `toralFormDiscriminant_of_rootPrime`. In particular, if
$A_i$ replaces row $i$ by the coordinates $b$ of a fixed form $x$, then
$$
  (\det A)^2 \mid D \mid (\det A_i)^2.
$$
The polynomial coordinates make $S$ integrally closed by unique
factorization. Hence `IsIntegrallyClosed.pow_dvd_pow_iff` gives
$\det A\mid\det A_i$.

With $b$ viewed as a column, the coefficient equation is $A^t c=b$.
The Cramer vector of $A^t$ at $b$ has entries $\det A_i$, so it equals
$(\det A)c$ for some $c$ over $S$. Multiplying by $A^t$ and cancelling
$\det A$ proves the equation. The nonzero determinant also gives
injectivity and hence uniqueness. Applying a Weyl element to the
expansion of $x$ acts on its coefficients by semilinearity and fixes
both $x$ and the rows. Uniqueness puts every coefficient in $C$.
This proves spanning over $C$, and uniqueness for $x=0$ proves linear
independence.
