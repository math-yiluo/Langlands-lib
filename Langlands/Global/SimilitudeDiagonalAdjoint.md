# Changing a rational adjoint matrix

Write $X^*$ for transpose followed by the coefficient involution. A
matrix chart $e$ with Gram matrix $G$ represents a rational involution
$\sigma$ if $G^*=G$ and $e(x)^*G=Ge(\sigma x)$. In the conventions of
`SimilitudeMatrixAdjoint`, `diagonalGramUnit` forms the diagonal matrix
of a family of units, with inverse given by their entrywise inverses.

* `IsMatrixAdjoint.exists_diagonal` applies
  `exists_gramCongruence_diagonal` to obtain $P^*GP$ diagonal with
  symmetric unit entries. The new chart $f(x)=P^{-1}e(x)P$ has precisely
  this Gram matrix, by $Pf(x)=e(x)P$ and its adjoint.
* `IsMatrixAdjoint.exists_twist` works in the original chart. For a
  second invertible hermitian matrix $G'$, take $e(u)=G^{-1}G'$.
  The equality $G e(\sigma u)=e(u)^*G=(G e(u))^*=G'=Ge(u)$ gives the
  required symmetry. `IsMatrixAdjoint.twist` now gives Gram matrix $G'$
  for the twist. `IsSecondKind.twist` follows from invariance of the
  restriction to the center under inner conjugation.
* `IsMatrixAdjoint.intertwines` uses the adjoint identities and cancels
  the invertible Gram matrix. Thus if two charts $e,f$ present two
  involutions with the same Gram matrix, $f^{-1}e$ intertwines them.
