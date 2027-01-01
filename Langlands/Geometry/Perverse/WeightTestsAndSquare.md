# Combining the affine tests with the external square

`weightSubquotients_of_tests_and_square` assembles the geometric inputs
of the amplification argument of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.3.1, pp. 134–135.
The implication is conditional.

* `TestVanishing` and `TestDetection` imply `OneSided` by
  `oneSided_of_tests`. They refer to compactly supported cohomology of
  affine étale restrictions of the realization and its Weil dual.
* `externalHeart` proves that the external product belongs to the heart.
  `square_arrow` then supplies an arrow on external squares.
  For mixed $K$, `SquareBounds` says that each weight bound at $v$ on
  $K$ is equivalent to the corresponding bound at $2v$ on
  $K\boxtimes K$. For the upper bound use preservation on the source
  and reflection on the target. For the lower bound use preservation
  on the target and reflection on the source. This gives `DoublingMixed`
  by `doublingMixed_of_square`.

`weightSubquotients_of_doublingMixed` finishes the argument by halving
the error and passing to the limit.
