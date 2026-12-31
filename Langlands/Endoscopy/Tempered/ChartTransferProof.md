# Ordinary matching from a common invariant near the identity

`chartTransfer` proves `ChartTransferStatement`. It constructs the three
identity neighborhoods in `Generic.FactorNeighborhoods` before choosing a
scale or any tests. The common invariant determines which indices need a
chart comparison.

## From one conjugate to a measured class

Fix a row satisfying `ChartRows.Corresponds` at index \(\gamma\) and scale
\(t\). For a term at \(x\) paired with a representative \(y\), write
\(z=w^{-1}yw\) for the new representative provided by the correspondence.
Put \(X_g=t^2(g^{-1}\cdot x)\) and \(Z_g=g^{-1}zg\). By hypothesis some
\(X_u\) lies in the chart source with \(e(X_u)=Z_u\).

For any \(g\), the inverse of \(u^{-1}g\) carries \(X_u\) to \(X_g\) by
commutation with scalars, and conjugation by \(u^{-1}g\) carries \(Z_u\)
to \(Z_g\). Thus `ConjugacyChart` gives

\[
   Z_g=e(a)\quad\Longleftrightarrow\quad X_g=a
   \qquad (a\in\operatorname{source}(e)).
\]

If \(X_g\) lies in the source, take \(a=X_g\). If \(Z_g\) lies in the
target, take \(a=e^{-1}(Z_g)\). These choices give simultaneous membership
and the image formula in `InChartAt`. The weight of the class at \(z\) is
the original factor at \(y\), which by hypothesis equals
\(\mathrm{dilationRadius}(t)^d\) times the Lie weight.

`ChartRows.Corresponds.classes` uses the equality of quotient measures
twice. Its first projection identifies the stabilizer of \(x\) with the
centralizer of \(z\). For the integral, `evaluate` takes the subgroup,
quotient measurable space and measure together and evaluates the integrand
on a representative of each coset. Since the orbit function descends,
this gives the class integral. Rewriting the whole triple gives the
integral at \(z\) with the measure transported by \([g]\mapsto[w^{-1}g]\).
The identity-twist case of `twistedOrbitalIntegral_twistedQuotientConj`
identifies this with the original orbital integral at \(y\). Summing with
`Fintype.sum_equiv` along the given bijection yields the equality of
`groupValue` and `ordinarySum` on every group test.

## Localization of the tensor equation

Choose \(v^{-1}(U)\) on the source and identity neighborhoods \(V,W\)
with \(V\times W\subseteq (v')^{-1}(U)\) on the target. Continuity at the
identities and equality of their invariant values give these neighborhoods.
For tests supported as prescribed, linearity, `Distribution.tensor_apply_tensor`
and `orbitalIntegralLinear_apply` reduce the equation at \(\gamma\) to

\[
 T_\gamma(f)=\sum_i L_\gamma(u_i)R_\gamma(z_i),
\]

where each symbol denotes its `ordinarySum`. Only the two target sums
need `Converges` to form the tensor distribution.

If \(c(\gamma)\in U\), take the common row index supplied for \(\gamma,t\).
Apply the assumed chart equation to the three class families constructed
above and substitute their sum equalities.

If \(c(\gamma)\notin U\), `orbitalIntegral_eq_zero_of_forall` implies that
a nonzero source sum would put some conjugate in the support of \(f\),
forcing \(c(\gamma)\in U\). A nonzero product on the right would likewise
put a pair of conjugates in \(V\times W\), again forcing \(c(\gamma)\in U\)
by the pair invariant. Hence the source sum and each target product vanish.
