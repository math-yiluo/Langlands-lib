# Detecting the Harris determinant condition over an infinite field

`KottwitzPointCount.FieldLieActionPDetConverseStatement B Dat f α` is the
converse of `fieldLieActionP_det` in `HarrisKottwitzFieldLie` for an infinite
field $k$. Take an abelian scheme $B$ over $\operatorname{Spec} k$, Harris
prime-local data `Dat`, a ring homomorphism $f$ from the prime-local integer
ring of $K$ to $k$, and a prime-local algebra action $\alpha$ of `Dat.order`
by elements of `EndP p B`.

Write $b_t$ for `Dat.basis t` and $\rho$ for `fieldLieActionP` with scalars
induced by $f$ and action induced by $\alpha$. The hypothesis is
$$
\det\left(\sum_t z_t\,\rho(b_t)\right) = (f_*\,\texttt{Dat.determinant})(z)
\quad\text{for every } z\in k^{\texttt{Dat.rank}}.
$$
Here $f_*$ maps the polynomial coefficients by $f$. The conclusion is
`Dat.DeterminantCondition` over $\operatorname{Spec} f$ as defined in
`HarrisKottwitzPrimeLocalTuple`. On every finite free chart of the Lie sheaf
and every smaller open, the section determinant polynomial agrees with the
prescribed polynomial mapped to that ring of sections. This formulation
requires no tuple or choice of polarization. Infinitude allows evaluations
to detect polynomial equality, which can fail over a finite field.
