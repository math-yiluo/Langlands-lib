# The Fourier identity from eventual agreement on short pairs

`FixedTraceLimitStatement` is an internal reduction for the geometric trace
identity in Waldspurger, *Une formule des traces locale pour les algèbres
de Lie p-adiques* (1995), §V. It uses limits of finite linear combinations
of compact truncations. Construction of suitable geometric truncations and
identification of the weights with the appropriate Arthur weights are
separate from this statement.

## Data and sum

Assume `OrbitalBoundStatement` and take a connected reductive group over
a characteristic-zero nonarchimedean local field, affine and locally of
finite type as in Lean. Fix a kernel \(P\) with coherent measures, a
normalization \(N\), a system of Cartan representatives \(x_i\), and an
`OrbitMeasure` for a subgroup \(A\) acting trivially on the Lie algebra.
Write \(T_i\) for the torus at \(x_i\), \(\pi_i\) for its left quotient
map, and \(V_i\) for a complex weight on the square of this quotient.
For Schwartz–Bruhat tests \(f,g\), `fixedTraceSum` is
\[
 J_V(f,g)=\sum_i\frac{N.b(x_i)}{N.a\,\mathrm{weylOrder}(G,x_i)}
    \int_{\mathfrak t_i} J_i(V_i;f,g)(Z)\,dZ_i.
\]
Here \(dZ_i=P.dZ(x_i)\) is the self-dual Cartan measure. The density
`fixedCartanPair` uses the product of the two fixed quotient measures at
\(x_i\), the absolute Lie discriminant and the two conjugated tests, with
value zero off the regular set.

## Approximation hypotheses and conclusion

For each natural number \(n\) take finitely many compact open cutoffs
\(U_{nj}\) in the left quotient by \(A\), their compactly supported
continuous lifts \(b_{nj}\) satisfying `IsCutoffLift`, and complex
coefficients \(c_{nj}\). These data are common to the Cartans and tests.
For each \(i\), let \(W_{nj}\) be `fixedCutoff` at \(x_i\) for \(b_{nj}\).
`AgreesOnShortPairs` requires measurability of \(V_i\) and the following
properties for some natural-valued length function \(L\), \(D\ge0\) and
integer \(m\ge0\), which may depend on the Cartan.

* At \((\pi_i p,\pi_i q)\) one has \(|V_i|\le D(1+L(p)+L(q))^m\).
  Eventually \(\sum_j |c_{nj}|\le D\) and \(|W_{nj}|\le D n^m\) everywhere.
* For every pair of tests there is \(a>0\) such that, at each regular
  Cartan point \(Z\), every \(p\) with either test nonzero at
  \(p^{-1}\cdot Z\) has a representative of length at most
  \(a\,\mathrm{logScale}(Z)\) in the same left coset. Eventually in \(n\),
  \(\sum_j c_{nj}W_{nj}=V_i\) on all pairs with \(L(p),L(q)\le an\).

Under these assumptions the regular inner orbital integrals and the
Cartan integrals for \(V_i\) converge absolutely. The combination of
`truncatedKernel` values on \(U_{nj}\) with coefficients \(c_{nj}\) tends
to \(J_V(f,g)\) as \(n\to\infty\), and
\(J_V(f,\widehat g)=J_V(\widehat f,g)\), using the kernel's Fourier
transform on each side.
