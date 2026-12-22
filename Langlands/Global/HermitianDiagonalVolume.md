# Finite covolume for diagonal forms and plane stabilizers

`diagonalBasisGram` records the full algebra-valued pairing in a rational
basis. Two bases with the same Gram matrix are related by a rational
isometry, since the linear equivalence taking one basis to the other
preserves the pairing on basis pairs and hence everywhere by bilinearity.

For an anisotropic diagonal form with symmetric unit coefficients over a
finite dimensional simple rational algebra, `exists_compact_diagonal_span`
gives a fixed compact set containing the images of a spanning set for every
adelic isometry. Extract a basis and reindex by the rational dimension.
`exists_finite_diagonalGram` bounds all entries of the resulting Gram matrices
by a finite set, so only finitely many matrices occur.

For each matrix that occurs, choose one of the corresponding bases. Given
an adelic isometry, multiply it on the right by the rational isometry taking
the chosen basis to the one extracted for it. This product maps the chosen
basis into the fixed compact set. `exists_compact_diagonal_columns` places
all such products in a finite union of compact sets. Inverting gives compact
representatives for the left quotient. Discreteness and
`HasFiniteHaarDomain.of_compact` give finite covolume.

For a division algebra with involution of the second kind, the induction
in `HermitianDiagonalInduction` now applies unconditionally to symmetric
unit coefficients. `hasFiniteHaarDomain_diagonal` gives finite covolume for
the diagonal isometry group, and `finitePlaneStabilizers` gives it for the
stabilizer of the specified vector at every rational level of the form
extended by a hyperbolic plane, including level zero.
