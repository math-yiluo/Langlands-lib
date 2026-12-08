# Transfer from fixed real compact coordinates

`RealCompactPresentationTransferStatement` starts with a presentation `P` of
maps between real block inductions, an entire scalar `d`, and a family of
linear maps `T` between the fixed induced spaces at `x` and `σx`. Every
algebraic scalar coordinate of `T` on a fixed input is entire. The cleared
comparison on the compact chart is
`P.den t • compactRestriction (T t f) = d t • P.chartNumerator t (compactRestriction f)`.
At a point `s` where `d s ≠ 0` the statement gives a regular presentation `R`
with `P.den t • R.num t = R.den t • P.num t` for all `t`.

The construction uses the parameter independence of compact restriction and
the affine dependence of the real Lie action in fixed compact coordinates.
The comparison supplies equivariance where `P.den` is nonzero. Analytic
continuation supplies equivariance at every parameter.
