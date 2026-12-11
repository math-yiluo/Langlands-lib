# Unit signs in both local regular matching sums

`regularLocalCentralizerSigns` proves the local sign-removal clause of
`CommutativeCentralizerSignStatement`. The tests, the measures and the ordinary
and twisted representative families are the ones in that statement.

The ordinary stable class contains the reference point, so its representative
family has an element. Stable conjugacy preserves the matrix characteristic
polynomials, which are separable at the regular reference point. On each affine
test, two points of the representative's centralizer commute because the scalar
extension of the matrix commutant is commutative. Applying this calculation to
the projections from the product of the affine centralizer with itself proves
commutativity of its group law.

The local inner-form isomorphism transfers commutativity to the common quasi-split
model. `commutativeLocalCentralizerSign` gives sign one for every ordinary and
twisted model in the two sums. This uses the split-rank formula for Kottwitz's
sign in *Sign changes in harmonic analysis on reductive groups*, Trans.
Amer. Math. Soc. **278** (1983), pp. 289–290 and 296–297.
