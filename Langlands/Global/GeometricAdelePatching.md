# Patching geometric adelic lifts

Let \(q:X\to Y\) be smooth and surjective over a number field \(F\), with
\(X\) affine and \(Y\) separated over \(F\). Write \(A\) for the adele ring.
Suppose \(d\in Y(A)\) and \(p\in X(A)\) have \(q(p)_v=d_v\) for all but
finitely many places. Then `lift_of_eventually` gives a lift of \(d\) over
\(\overline F\otimes_F A\). This separates the finite set of exceptional
places from the problem of finding an adelic approximate lift.

## Finite changes of coefficients

First work with the tensor factors reversed. The map `projections` from
\(A\otimes_F\overline F\) into the product of the local tensors
\(F_v\otimes_F\overline F\) is injective. In a basis of \(\overline F/F\)
the projections act coefficient by coefficient, and adelic coefficients
are determined at all places. The image is closed under finite changes.
Indeed a local pure tensor extends by putting its first factor at one place
and zero elsewhere. Additivity gives the same for any local tensor, and
induction corrects finitely many discrepancies.

For `patch` apply this to each value of a coordinate function on an affine
scheme. The resulting homomorphism into the product has image in the range
of `projections`, so it factors through the geometric adele ring.

## Checking the quotient and finding lifts

`ext_of_injective` shows that separated scheme points agree if they agree
after an injective change of coefficients. The equalizer is a closed
immersion into an affine scheme and its map on global sections is injective
by factorization, so the immersion is an isomorphism. Apply this to
`projections`, then use injectivity of point comparison for products of
rings on quasi-separated schemes. This proves `ext_project`.

For each place the fiber over \(d_v\) is smooth and nonempty. It has a point
over a finite separable extension of \(F_v\), which maps to the local tensor
by `GeometricLocalTensor.finite` or `GeometricLocalTensor.infinite`.
Keep the original point wherever it works and take these local lifts elsewhere.
Patch on \(X\), check equality on \(Y\) by `ext_project`, and exchange the
tensor factors.
