# Witt coordinates for the Harris signature

For two distinct coordinates `a` and `b`, `wittBasis` sends their values
`(x a, x b)` to `(x a + x b, x a - x b)` and fixes every other coordinate.
Its inverse takes the half-sum and half-difference. Exchanging the Witt
coordinates therefore fixes the new `a` coordinate and negates the new `b`
coordinate.

The induced algebra equivalence `wittConjugation` takes the swap matrix to
`signatureAt b`. Since conjugation preserves products, a matrix belongs to
the compact Lie subalgebra in Witt coordinates exactly when its conjugate
commutes with `signatureAt b`. For dimension `r + 2` and `b = Fin.last (r + 1)`,
this diagonal involution is `signatureMatrix (r + 2) (r + 1)`.

The basis change is the elementary sum-and-difference diagonalization of a
hyperbolic plane. It relates the rank-one matrix Iwasawa coordinates to the
diagonal Hermitian model for the Harris real pair. Kottwitz gives the real
centralizer and the unitary signature factors in §1, pp. 654–655.
[Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*](https://doi.org/10.1007/BF02100620)
