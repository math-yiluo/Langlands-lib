# A projective involution and its strongly regular neighbours

`PGL2InvolutionStatement` is a field-point calculation for the untwisted
split group with trivial character. It applies over any characteristic-zero
field `k` in universe zero, in particular over ℚ, its completions and their
algebraic closures. The example is derived from the separate rational and
geometric component counts in Mœglin–Waldspurger. It is not an example
quoted from the book.

Write \(M=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\),
\(D=\operatorname{diag}(1,-1)\), \(\epsilon=[M]\) and \(d=[D]\).
`M` uses `PGL2ScalarGraph.swapMatrix` at the unit \(-1\).
The statement asks for all of the following facts.

* The projective class is nontrivial of square one. Its lift has centralizer
  the invertible matrices \(aI+bM\). Their projective image is `torus k`.
* The scalar translates of \(M\) conjugate to it have scalars exactly
  \(1,-1\), with \(D\) realizing the negative sign. Indeed, squaring the
  equality of conjugates forces the square of the scalar to be one.
  Thus `full k` is the union of the torus and its distinct coset by \(d\).
  Conjugation by \(d\) induces inversion, nontrivially (try \([I+M]\)).
  The field-point coset space `Components k` has cardinality two.
* The matrices \(tI+M\), \(t^2+1\ne0\), give the involution at zero.
  For \(t\ne0\), trace forces the conjugating scalar to be one, leaving
  exactly the torus as projective centralizer.
* Throughout this chart there is one rational orbit in the stable class.
  `Stable k a b` uses a projective conjugator \(y\) over the algebraic
  closure with \(y\sigma(y)^{-1}\) in the torus for every \(\sigma\).
  It is intended only for the indicated first arguments. Lifting \(y\)
  to an invertible matrix, this condition makes the conjugate of
  \(tI+M\) itself Galois fixed. Its characteristic polynomial is
  \((X-t)^2+1\), with distinct roots. A cyclic basis over \(k\) thus
  gives ordinary conjugacy. Geometric conjugacy of the projective
  elements alone does not impose this Galois condition at zero.

The torus coordinates come from the regular representation of
\(k[u]/(u^2+1)\) in the basis \((1,u)\). The norm is \(a^2+b^2\).
This describes the field points used in the calculation. The statement
leaves the identification with the scheme identity component, the action
on that component quotient and the measure comparison separate.

## Sources and conventions

* `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  I.4.4 (st1), pp. 81–82 and I.4.8, pp. 86–89. The latter uses strongly
  regular neighbours for stable descent.
* `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
  VI.2.3(7), p. 626, VI.5.1, p. 693, VII.1.9–11, pp. 767–771 and
  VII.5.8(3), pp. 828–829. The first index uses rational points.
  The last comparison uses fixed geometric components and scalar
  translations of a stable class in a central extension.
