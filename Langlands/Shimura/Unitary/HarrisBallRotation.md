# Compact phase rotations on weighted ball polynomials

For \(u\in\mathbb C\), `ballPhaseMatrix` is the diagonal matrix
\(c_u=\operatorname{diag}(1_r,u)\). When \(|u|=1\), this matrix preserves
the signature and fixes the origin. Its commutation with the stabilizer
follows from the vanishing off-diagonal blocks of a stabilizer matrix.
The fractional linear map of \(c_u\) sends \(z\) to \(u^{-1}z\) and its
Levi factor is \(c_u\) itself.

Let \(T\) be a `BallLeviAction` and let \(W\) be a `BallSectionWeight`
satisfying \(W(z)=T(J(s_z,z))\). In particular, \(W\) has bounded squared
operator norm times the invariant volume density on the open ball.
`ballInducedOperator_ballWeightedToLp` transfers a pointwise transformation
of continuous closed-ball sections in Levi coordinates to the corresponding
weighted \(L^2\) classes. The proof pulls back the almost-everywhere
representative equality by the measure-preserving inverse coordinate map
and uses `BallLeviAction.trivialization_equivariance`.

If \(T(c_u)=\eta\,\mathrm{id}\), pulling a monomial of degree \(n\) back
by \(c_u^{-1}\) multiplies it by \(u^n\). Its weighted image thus transforms
by \(\eta u^n\). The equality locus of the induced operator and scalar
multiplication is a submodule, so the equality extends to
`ballHomogeneousDegree W n` by the description of that degree space as
the sum of weighted monomial images.
