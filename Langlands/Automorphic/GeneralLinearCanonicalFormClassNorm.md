# Linearity and norms of canonical classes of continuous forms

Let \(F\) be a number field and \(G = \mathrm{GL}_{r+1}\). For a vector \(v\) of
the canonical space \(L^2\) of the quotient by the rational points and the
split centre, and a continuous rational-invariant function \(f\), the relation
`IsCanonicalGeneralLinearFormClass F r v f` says that \(v\) is the class of
\(f\). The class is read through the identification `canonicalL2Equiv` with
the \(L^2\) space of the positive-torus quotient.

## Linearity

The relation is linear:

- `isCanonicalGeneralLinearFormClass_zero`: \(0\) is the class of \(0\);
- `IsCanonicalGeneralLinearFormClass.add`, `.smul`, `.sub`: classes of sums,
  scalar multiples and differences;
- `IsCanonicalGeneralLinearFormClass.sum`: classes of finite sums.

They follow from the corresponding facts `IsGeneralLinearFormClass.add` and
`IsGeneralLinearFormClass.smul` for the positive-torus quotient and the
linearity of `canonicalL2Equiv`.

## Norms

`CanonicalFormClassNormStatement F r` states that, if \(v\) is the class of
\(f\), then
\[
  \|v\|^2 = \int_{G(F)\backslash G(\mathbb A)^1} |f(q)|^2 \, dq ,
\]
the integral of \(|f|^2\) over the norm-one rational quotient
(`NormOneRationalQuotient`, `normOneRationalQuotientHaarMeasure`), with \(f\)
evaluated at chosen representatives `q.out`. It is stated in extended
nonnegative reals. `enorm_sq_eq_lintegral_of_isCanonicalGeneralLinearFormClass`
proves it and `canonicalFormClassNorm` records the statement.

The proof has four steps. The identification `canonicalL2Equiv` is an
isometry. The norm of an \(L^2\) class is the square root of the integral of
the squared modulus of a representative. The Haar measure of the positive-torus
quotient is the image of the norm-one quotient measure under
`normOneToPositiveQuotient`. Finally, the continuous representative pulls back
to \(f\) (`evaluate_continuousGeneralLinearEquiv_at_point`).

With these facts, the \(L^2\) distance between two classes of continuous
functions is the norm-one quotient \(L^2\) norm of the difference of the
functions, which is how pointwise bounds give \(L^2\) bounds.
