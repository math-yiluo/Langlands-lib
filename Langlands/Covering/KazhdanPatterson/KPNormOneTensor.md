# A norm-one slice for a finite tensor

`Langlands.TraceFormula.kpNormOneTensor` proves `KPNormOneTensorStatement`.
Let $q$ be a rational matrix of determinant one over a number field $K$.
On a finite set $S$ of finite places, take Schwartz–Bruhat tests whose
nonzero values occur only on matrices with determinant of completion norm
one. Form `GlobalizationTensor.finiteTest` with the integral subgroup
indicator away from $S$. For every finite adelic matrix in its closed support,
pairing that matrix with the infinite part of $q$ gives an adelic point in
`normOneSubgroup` under the general linear group comparison. This supplies
the slice condition in `KPArchimedeanOrbitIsolationStatement`.

## Derivation

The finite test is locally constant, so its nonzero set is closed. Nonvanishing
forces every prescribed factor to be nonzero and the away component to be
integral with integral inverse. The determinant norm is therefore one at all
finite places, using `RankinSelbergGlobal.DeterminantProducts.norm_det_localIntegral`
away from $S$. Determinants commute with projection to each finite place and
to the infinite adeles. At infinity the determinant itself is one since
$\det q=1$. The product in `IdeleAbsoluteValue.coe_full` is thus one.
`GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm` turns
this computation into the claimed subgroup membership.
