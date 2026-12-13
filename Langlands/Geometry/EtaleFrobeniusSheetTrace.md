# Restriction of the Galois trace to a point sheet

Let $f:Y\to X$ be a finite étale surjection with a finite Galois action
$\rho_i$ and let $Z$ be its fibre at a rational point $x$. Write $a:Z\to Y$
for the projection and $p$ for the structural map of $Z$. Suppose given
rational points $c_i$ of $Z$ indexed by the group, with
$a c_i=\rho_i a c_1$. The hypotheses include properness of $p$ and every
$c_i$, openness of the immersion $c_1$, and disjointness of the images of
$c_i$ and $c_1$ for every $i\ne 1$.

`pointSheetInclusion_galoisTrace` proves `SheetGaloisTraceStatement`. For
$M$ in the bounded constructible category `LambdaAdicRealization.Realized`,
put $K=f^*M$. The composite

$$
c_1^*a^*K \longrightarrow Rp_!a^*K
  \xrightarrow{\mathrm{BC}^{-1}} x^*Rf_!K
  \xrightarrow{x^*\mathrm{Tr}} x^*M
$$

of inclusion of the sheet, inverse base change and the Galois trace equals
the two inverse composition comparisons through $(a c_1)^*K$ and $f a c_1=x$.
In particular the coefficient on this sheet is one.

The proof uses `galoisLowerShriekTrace_at_lift` to express the trace as a sum
over translates. The lemma `term_eq` allows one to write each translated lift
as $a c_i$. The calculation `baseChange_comp_pointSheetEvaluation` turns
each term after inverse base change into evaluation at $c_i$ followed by its
pullback comparisons. In `sheet_sum` one distributes the inclusion over this
sum and keeps just the identity term. The needed vanishing follows from
`pointSheetInclusion_comp_evaluation_eq_zero` and disjointness. The identity
term uses `pointSheetInclusion_comp_evaluation`. The geometric construction of
the points and verification of disjointness are separate from this calculation.
