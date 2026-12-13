# Evaluating proper base change on a sheet

Let $f:Y\to X$ be proper and let $Z$ be the fibre over the rational point $x$,
with projections $a:Z\to Y$ and $p:Z\to\mathrm{Spec}(\Omega)$. Take a rational
point $b$ of $Z$ and put $y=a\circ b$. The statement assumes properness of $p$
and $b$ explicitly. Coefficients and the prime-to-characteristic assumption are
those of `LambdaAdicRealization.Realized` and the bounded constructible functors.

`PointSheetBaseChangeStatement` is the equality proved by
`baseChange_comp_pointSheetEvaluation`. For a complex $K$ on $Y$, start with
$x^*Rf_!K$. Base change followed by evaluation at $b$ gives the same map to
$b^*a^*K$ as the composite

$$
x^*Rf_!K \longrightarrow x^*Rf_*K \simeq y^*f^*Rf_*K
  \xrightarrow{y^*\epsilon_f} y^*K \simeq b^*a^*K.
$$

The first arrow is the proper comparison. Both isomorphisms are the pullback
composition comparisons, using $f\circ y=x$ for the first one.

The identity follows from the functoriality of the six operations in
`WeilConjectures`. The proof uses `pointSheetEvaluation_eq_counit` to replace
evaluation by the pulled-back counit for $p$. The proper base change comparison
in `TraceFormula.BaseChangeCoherence` turns the exchange into ordinary direct
image base change. Naturality moves this exchange through the identity and
composition comparisons. The counit identity for `Adjunction.exchangeRight`
then replaces it by the square comparison followed by the pullback of
$\epsilon_f$. Finally, `section_paste_comp` identifies the pasted square
comparison using the associativity and unit laws for pullback and the equality
$p\circ b=1$. This calculation applies separately to each point of the fibre.
