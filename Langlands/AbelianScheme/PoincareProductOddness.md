# The odd first Chern class of the Poincaré bundle on the product cover

Let \(R\) be a local ring and \(A\) an abelian scheme over
\(\operatorname{Spec}R\), with the data of `dualAbelianSchemeFromEvaluation`
giving the dual abelian scheme \(A^\vee\) and the named Picard premises. Let
\(U\) and \(V\) be finite affine open covers of \(A\) and \(A^\vee\) with
involutive chart assignments \(\alpha\), \(\beta\) for the inversions, that is,
the inversion maps \(U_i\) into \(U_{\alpha(i)}\) and \(V_j\) into
\(V_{\beta(j)}\).

The product \(P=A\times_R A^\vee\) is the underlying scheme of the product
abelian scheme, the chosen pullback of the two structure morphisms
(`abelianProductIsPullback`). Its affine product cover \(W\) consists of the charts
\(p_1^{-1}U_i\cap p_2^{-1}V_j\). The inversions of the two factors
(`firstFactorInversion`, `dualFactorInversion`) map product charts into product
charts with the assignments \(\alpha\times\mathrm{id}\) and
\(\mathrm{id}\times\beta\) (`firstFactorInversion_chart`,
`dualFactorInversion_chart`).

`exists_odd_poincareFirstChernClass` produces a class \(c\in H^2_{\mathrm{dR}}(P/R)\)
computed on \(W\) together with a finite affine refinement \(V'\) of \(W\) and
frames of the Poincaré bundle \(\mathcal P\) (`poincareOnProduct`) on \(V'\),
such that the refinement of \(c\) to \(V'\) is the first Chern class of
\(\mathcal P\), and \(c\) is negated by the pullbacks along both inversions.

The proof applies `exists_odd_firstChernClass`. The product is smooth, proper
and hence separated, quasi-compact over the affine base, and its relative
differentials have a finite free global frame by
`exists_finiteFreeRelativeDifferentials` for the product abelian scheme. The
inversions are commuting involutions over the base, and the Poincaré bundle is
inverted by both of them (`nonempty_firstFactorInversion_tensor_iso`,
`nonempty_dualFactorInversion_tensor_iso`).
