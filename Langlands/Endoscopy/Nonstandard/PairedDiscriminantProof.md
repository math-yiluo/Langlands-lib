# Paired toral points have the same discriminant factor (proof)

`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.pairedDiscriminant` proves
`PairedDiscriminantStatement` of [NgoRealizationSteps](NgoRealizationSteps.md).

## Valuation lemmas

For a field $K$ with an additive valuation $v$ with values in `WithTop ℝ`:

- `addValuation_natCast_nonneg`: $v(n) \ge 0$ for every natural number $n$, by induction from
  $v(1) = 0$ and the ultrametric inequality.
- `addValuation_natCast_eq_zero`: if $K$ has prime characteristic $p$ and $p \nmid n$, then
  $v(n) = 0$. The inverse of $n$ in the prime field is the image of a natural number $r$, so
  $v(n) \ge 0$ and $v(r) = -v(n) \ge 0$, and $v(n)$ is finite because $n \ne 0$ in $K$.
- `addValuation_prod`: $v$ of a finite product is the sum of the values.

## Proof

Let $p$ be the characteristic of $k$; it is prime by `GoodResidueCharacteristic ψ k`, and the
separable closure $K$ of $k((t))$ has characteristic $p$. Write $v$ for the valuation
`LocalField.algebraicExtensionAddValuation` on $K$. It suffices to show
$v(\prod_i X(\alpha_i)) = v(\prod_j Y(\beta_j))$.

By `pairedUnits` applied with coefficients in $k$, either $2$ is a unit in $k$ or both root
systems are empty. In the second case both products are empty.

In the first case $p \ne 2$. By `rootScaling` there are a bijection $\sigma : I_B \to I_A$ and
positive rationals $q_j = a_j / b_j$ with $\psi^*(\beta_j) = q_j\,\alpha_{\sigma j}$, where
$b_j$ divides $2n$ whenever $n\,\psi^*(\beta_j)$ is integral and $|a_j|$ divides $2n$ whenever
$n\,(\psi^*)^{-1}(\alpha_{\sigma j})$ is integral. By `denominator` there are $n_0$ prime to $p$ and
integral maps $f, g$ with $\psi^*(n_0 x) = f(x)$ and $(\psi^*)^{-1}(n_0 y) = g(y)$ rationally, so
$b_j$ and $|a_j|$ divide $2n_0$, which is prime to $p$.

Since rationalization of the free lattice $X^*(A)$ is injective, $b_j f(\beta_j) = n_0 a_j
\alpha_{\sigma j}$ in $X^*(A)$. Applying $X$ and `PairedPoint` at $(n_0\beta_j, f(\beta_j))$ gives
$$ b_j\, n_0\, Y(\beta_j) = n_0\, a_j\, X(\alpha_{\sigma j}) $$
in $K$. The integers $b_j$, $n_0$ and $|a_j|$ are prime to $p$, so their valuations vanish, and
$v(Y(\beta_j)) = v(X(\alpha_{\sigma j}))$. Summing over $j$ and reindexing by $\sigma$ gives the
equality of the valuations of the two products, and hence of the two discriminant factors.

The proof uses neither the Levi pair nor the regularity of $X$, which the statement also
assumes.
