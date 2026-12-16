# Detecting integral vectors with a marked period frame

Let $l$ identify an abelian variety $B'$ rationally with the object $B$
of a `CrystalFrame` of period $d$, intertwining their virtual Frobenii.
Assume that $B'$ has the prescribed Harris dimension over an algebraically
closed perfect field of characteristic $p$ and that its integral crystal
has a basis satisfying $F^d b_i=\pi'^* b_i$. `CrystalFrame.inverseCovectors` pulls the frame covectors back
to the rational crystal of $B'$ by precomposing them with the crystalline
pullback along $l^{-1}$.

`VirtualDatum.CrystalFrame.integral_of_inverse_tests` says that a vector
of this rational crystal belongs to the integral crystal if every such
covector integral on the crystal takes a Witt-integral value on the vector.
The proof derives the test from the frame's fixed-field, Frobenius and
descent identities and the following two linear algebra facts.

* `CrystalPeriod.exists_dualBasis_preimage` treats an injective semilinear
  family of functionals with values on a basis in the image of the
  coefficient field. If the parameter dimension equals the basis size,
  all dual basis vectors occur. Indeed, descend the coordinate values to
  the coefficient field. The resulting linear map is injective by basis
  extensionality and hence surjective by dimension.
* `CrystalPeriod.integral_of_period_tests` uses `dual_integral_span` and
  `dual_baseChange_iff` to see that the dual basis functionals are integral
  on the original lattice. Applying these tests and expanding a vector
  in the basis gives a preimage in the lattice.

For the application the inverse pullback preserves injectivity. It commutes
with Frobenius and carries the period equation on $B'$ to the analogous
equation on $B$. Iterating the frame identity for Frobenius and applying
descent therefore shows that each coordinate is fixed by the $d$-th power
of Witt Frobenius. The frame embedding identifies this fixed field with
the coefficient field. The height formula and `HarrisTaylor.harris_algebra_finrank`
give the required dimension equality.
