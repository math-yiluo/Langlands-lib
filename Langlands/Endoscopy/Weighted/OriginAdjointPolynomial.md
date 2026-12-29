# Coefficients of the adjoint action of chart root elements

For a signed model `T` as in `OriginMatrixWeights`,
`Chart.SignedModel.rootElements` constructs the data `C.RootElements` of
`OriginIwasawa`. The map `C.atChart` identifies rational points of the base
change with geometric points and conjugates by the chart conjugator. For a
root $a$, `T.elem` applies this map to the Chevalley root element with
parameter $\epsilon_a s$. The sign is the one comparing the raw vector with
the first divided power.

Let $E_j$ denote the specialized integral divided powers for $a$, of matrix
size $n$. For a matrix $X$ the coefficient `conjugationCoeff` of degree $m$
is

$$
P_m(X)=\sum_{i+j=m}\epsilon_a^i(-\epsilon_a)^j E_i X E_j .
$$

`conjugation_expansion` multiplies the divided power exponentials for the
element and its inverse, collecting the terms with equal total degree.
As in `SplitExistence.divExp_mul` in `RootExp`, the reindexing identifies
nonzero summands on the rectangle $0\le i,j\le n$ with those on the
antidiagonals $i+j=m$ for $0\le m\le 2n$. Terms outside that rectangle
vanish because one of their divided powers is zero.
The coefficients vanish for $m>2n$. The constant term is the identity and
the linear term is the bracket with $\epsilon_a E_1$. Every summand shifts
weights by $ma$ and preserves any common lower bound on the valuations of
the entries. This calculation uses the integral divided powers before
specialization, so it works even when the characteristic divides $m!$.

The matrix action agrees with conjugation under `T.mat` by `mat_adjoint`
and `root_matrix`. To define endomorphisms on the Lie algebra, choose a
linear left inverse of `T.mat` and apply it to each matrix coefficient.
This immediately gives the expansion on the Lie algebra. Mapping back to
matrices gives the same polynomial at every parameter. The field is
infinite, so entrywise polynomial uniqueness gives agreement coefficient
by coefficient (`mat_coeff`). Above degree $2n$ both sides vanish.
In particular the choice of left inverse does not affect these coefficients.

The weight and valuation criteria of `OriginMatrixWeights` now give the
corresponding assertions in chart coordinates. `coeff_depth` works for all
rational depths at the origin. If the parameter has nonnegative valuation,
the polynomial expansion preserves each bound, and the inverse does too
by using the negative parameter. Thus `stabilizes` puts the element in
`C.splitStabilizer 0`.
