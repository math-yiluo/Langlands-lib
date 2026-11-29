# Real Lie derivatives of canonical quotient representatives

`canonicalL2LieDerivative` proves `CanonicalL2LieDerivativeStatement`
for every number field \(F\), every affine, locally finite-type connected
reductive group \(G\) over \(F\) and every smooth relative dimension of
\(G\), with no hypotheses beyond those of the statement.

## The two derivatives along one curve

Fix a real Lie direction \(X\) at the identity of \(G(F_\infty)\). The
left-invariant vector field `mulInvariantVectorField X` is smooth
(`contMDiff_mulInvariantVectorField`), so Mathlib's
`exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless` gives a local
integral curve \(c\) of it with \(c(0)=1\). Its velocity at zero is
the value of the field at the identity, which is \(X\).

The vector \(w\) is smooth for the restricted right action \(R\), so its
orbit map is differentiable at the identity. The chain rule along \(c\)
shows that \(t\mapsto R(c(t))w\) has derivative \(dR(X)w\) at \(t=0\) in
\(L^2([G])\).

For each point \(q\) of the quotient, let \(g=q_{\mathrm{out}}\) be its
chosen representative in \(G(\mathbb A_F)\). Right translation by
\(c(t)\), viewed in \(G(\mathbb A_F)\), changes only the archimedean
component, so \(\phi(g\,c(t))\) is the slice of \(\phi\) at the finite
component of \(g\), evaluated at the archimedean component times
\(c(t)\). By `isPlotSmooth_iff_contMDiff` this slice is a smooth function
on the real manifold \(G(F_\infty)\), and `hasDerivAt_mul_curve` computes
the derivative at \(t=0\) as the invariant derivative
`groupDirectionalValue` of the slice in the direction \(X\), at the
archimedean component of \(g\).

## Comparison almost everywhere

Full left invariance of \(\phi\) under the canonical rational subgroup
descends it to a function on the canonical quotient
(`LeftCosetSpace.lift`). The canonical measure is invariant under every
right translation (`canonicalMeasure_rightInvariant`), and translated
vectors are represented by translated functions
(`coeFn_rationalQuotientL2RightTranslate`). Hence for each time \(t\) the
vector \(R(c(t))w\) is represented almost everywhere by
\(q\mapsto\phi(q_{\mathrm{out}}\,c(t))\), and the Hilbert-space difference
quotient at \(t\) is represented almost everywhere by the scalar
difference quotient.

The Hilbert difference quotients converge in norm to \(dR(X)w\) as \(t\)
tends to zero through nonzero values. Norm convergence in \(L^2\) implies
convergence in measure (`tendstoInMeasure_of_tendsto_Lp`), which gives a
sequence of nonzero times tending to zero along which the quotients
converge almost everywhere (`TendstoInMeasure.exists_seq_tendsto_ae'`).
On the intersection of this convergence set with the countably many
conull sets on which the two difference quotients agree, the scalar
quotients converge both to the value of \(dR(X)w\) and to the pointwise
invariant derivative, and uniqueness of limits identifies the two.

## Sources

The positive right-translation and real orbit-derivative conventions are
those of Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
§4.2, printed pp. 106–107 (PDF pp. 121–122): display (4.1) defines the
left-invariant derivative of a function by
\(\frac{d}{dt}f(g\exp(tX))|_{t=0}\), and the following display defines
\(\pi(X)\varphi\) as the limit of \((\pi(\exp(tX))\varphi-\varphi)/t\)
over real \(t\). The Lean proof uses an integral curve of the
left-invariant field in place of the exponential curve; both have
velocity \(X\) at zero, so they give the same derivatives. The
comparison applies to the realization of vectors of a discrete
automorphic representation as functions in \(L^2([G])\) used in the
proof of Theorem 6.6.4, printed p. 172 (PDF p. 186).
