# Comparison of classes outside the exceptional maximal case

This statement isolates the class argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.7.4(i),
pp. 402–404, up to the use of central translation, and the nonexceptional
case in III.7.5(i), p. 405. It is conditional on the corresponding
reduction data for one stable distribution. The lattice convention is
integral span in split coordinates after clearing a common positive
denominator. The ordinary weights include the signs of the expansion.

`ClassReduction.rho` distinguishes the three cases.

* For a quasi-split inner identity datum, `IdentityTerms` takes the
  transferred input in the stable fibre of the source, together with the
  nonidentity terms of the stable recursion. The ordinary coefficients of
  this recursion use the given orbital basis, weights and constant term.
  `rhoIdentityJ` inserts the top $\sigma_J$ in the ordinary quotient as in
  II.3.8, p. 294. This avoids assuming top-level stability.
* In the induced case use the II.3.8 sum. `InducedCase` supplies the
  diagrams for II.3.10 and II.3.12. The stable induction equations and
  comparison for proper Levi spaces are inputs.
* In the centralizer case use the same sum. For each class there is a
  `CentralizerReduction` of III.7.1 with ordinary comparison and
  nonstandard comparison. The latter is required at an exceptional
  parameter only when the primed lattice misses a primed root. This is
  the scope of III.6.5 used on p. 403. For such a parameter `CoversRoots`
  requires that every ambient root belong to the image of the full
  primed root lattice.

For an ambient class $G$ containing every root and a different class $J$,
`ClassComparisonStatement` gives the missing primed root above $J$ at
each exceptional parameter with this coverage. It also gives equality of
the two tensors at $J$. When there are no exceptional parameters, $J=G$
is allowed. These conclusions concern the induction quotient itself.
Identifying the geometric case, proving the root lattice coverage in
the exceptional case, constructing the descent diagrams and establishing
their comparison inputs are separate from this implication. The statement
does not deduce the general maximal case from a nonstandard comparison.
