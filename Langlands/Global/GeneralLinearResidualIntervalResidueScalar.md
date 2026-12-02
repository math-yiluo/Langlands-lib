# The regularized scalar for reversing a residual interval

`regularizedReversalScalar` works on a complex array of the positions in one
interval. The inversion set of reversal is the set of all pairs `i < j`.
The ordinary factor at such a pair is `Λ(z) / (Λ(z+1) E(z))`, where
`z = s i - s j`, `Λ` is the completed self-pair function, and `E` is its epsilon
factor. For consecutive positions, the numerator is multiplied by `z - 1`
and continued to `z = 1`. The implementation uses `regularizeSimplePoles Λ z / z`
for the continued numerator. The lemma on regular points identifies this
product with the ordinary scalar multiplied by all adjacent-root equations.

If `s i - s (i+1) = 1` throughout the interval, subtraction gives
`s i - s j = j - i`. Thus the nonconsecutive factors have both L-arguments
in `Re z > 1`. At a consecutive pair the cleared numerator is a holomorphic
unit by the simple self-pole at 1, and its denominator uses the value at 2.
The proof takes right-half-plane regularity and nonvanishing and the epsilon
holomorphic-unit property as inputs. With these inputs, every factor is
analytic near the array after composition with its coordinate difference,
and their product is nonzero at the array. The coordinate differences also
show that the value is constant on the interval plane. The proof compares
it with the array `s i = -i`, which has the same differences.

For several intervals, the scalar of the permutation reversing all of them
is the product of these interval factors, since its inversions are entirely
within each interval. The result here supplies the single-interval
calculation in the definition of the constant in §II.2.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section II.2, pp. 645–646 (PDF pp. 42–43), the definition of `r(w_p, s)`,
`f_p(s)`, and their constant product on `V(p)`.
