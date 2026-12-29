# Contraction detected by a faithful differential

`NilpotentContraction.of_nilpotent_differential` supplies the geometric
contraction step in a matrix approach to Waldspurger's Lemma 3.3. It concerns
a split pinned reductive group over an algebraically closed field, under
`WaldspurgerGood` for a bound on the rank of the pinned character lattice.
If a vector has nilpotent image under the injective differential of a matrix
representation, some cocharacter has this vector in its positive weight space
sum.

The proof uses the following consequences of the root decomposition.

* A vector of weight zero comes from the Lie algebra of the pinned torus.
  Its matrix is semisimple, so nilpotence and injectivity force it to vanish.
  This handles the entire case of an empty root system.
* With roots present, the Coxeter bound and the nonzero height of a root give
  characteristic greater than three. Every central vector has weight zero.
  Indeed, in the direct sum decomposition its component at any root vanishes
  because bracketing with the corresponding coroot multiplies that component
  by two.
* The good prime condition makes each coroot square length nonzero, so
  `SplitKillingForm.isKilling_centerQuotient` gives a nondegenerate Killing
  form on the central quotient.

Let \(X\) be the original vector. The adjoint action of a nilpotent matrix is
nilpotent, hence so is the adjoint action of \(X\) and of its class modulo the
center. Apply `exists_lie_eq_of_isNilpotent_ad` in this quotient and lift the
resulting Euler element to \(D\). Then \(Y=[D,X]\) differs from \(X\) by a
central element. Thus \([2D,Y]=2Y\), and `GradedNilpotent.eigenvectorContraction`
contracts \(Y\).

By `dynamicLie`, \(Y\) lies in the Lie algebra of the associated unipotent
subgroup. Its matrix is therefore nilpotent. The matrices of \(X\) and \(Y\)
commute, so their difference is nilpotent as well. This difference is the
image of a central vector, which must vanish by the first two observations.
Consequently the same cocharacter contracts \(X\).
