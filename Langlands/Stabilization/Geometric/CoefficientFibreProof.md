# Inverting the residual and separating its coefficients

`Langlands.Stabilization.Geometric.coefficientFibre` proves
`CoefficientFibreStatement` in all five universes for arbitrary bases $A$
and $B$ of the same subspace $U$ of the complex linear dual of a test
space. See [the coefficient equations](CoefficientFibre.md) for the
correspondence with James Arthur, *A stable trace formula I. General
expansions*, §5 (5.3)–(5.5) and §7 (7.1)–(7.6), Lemma 7.2, pp. 74–75 and
92–97 (`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`).
The proof is pure linear algebra and does not follow a proof in the source.

## Three lemmas on finite expansions

- `CoefficientFibre.expansion_eq`: the finite sum
  $\sum_{\gamma\in\operatorname{supp} a} a_\gamma A_\gamma(f)$ equals the
  value at $f$ of the reconstructed form $A.\mathrm{repr}^{-1}(a)$. The
  inverse coordinate map is the finite linear combination of the basis
  vectors, and evaluation at a test is linear.
- `CoefficientFibre.change_apply`: the $\delta$-coordinate in $B$ of
  $A.\mathrm{repr}^{-1}(a)$ is
  $\sum_{\gamma\in\operatorname{supp} a} a_\gamma\,(B.\mathrm{repr}\ A_\gamma)_\delta$,
  again by linearity of $B.\mathrm{repr}$ and of evaluation at $\delta$.
- `CoefficientFibre.expansion_injective`: two coefficient vectors have
  the same $A$-expansion on every test if and only if they are equal. By
  `expansion_eq` equality on every test is equality of the reconstructed
  linear forms (extensionality of linear maps and of elements of $U$), and
  $A.\mathrm{repr}^{-1}$ is injective.

## The eight conclusions

Write $R=\sum_p\iota_p c_p t_p$, $b$ for the $B$-coordinates of
$A.\mathrm{repr}^{-1}(a)-R$, and $E_\epsilon$ for the endoscopic
coefficients. The branch $E_0$ reduces by simplification to
$A.\mathrm{repr}\ R$, and $B.\mathrm{repr}^{-1}(b)$ is the residual
$A.\mathrm{repr}^{-1}(a)-R$ itself.

1. Applying the linear map $A.\mathrm{repr}$ and the evaluation at
   $\gamma$ to the defining finite sum of $R$ gives
   $\sum_p \iota_p c_p (A.\mathrm{repr}\ t_p)_\gamma$, after reordering the
   scalar product.
2. Since $A.\mathrm{repr}^{-1}$ is linear and inverse to $A.\mathrm{repr}$,
   the residual is $A.\mathrm{repr}^{-1}(a-A.\mathrm{repr}\ R)$, and
   `change_apply` applied to the vector $a-A.\mathrm{repr}\ R$ gives the
   formula for $b_\delta$.
3. For $\epsilon=0$ the formula is the reduction of $E_0$. For
   $\epsilon=1$, additivity of $A.\mathrm{repr}$ splits off the term
   $A.\mathrm{repr}(B.\mathrm{repr}^{-1}b)$, and `change_apply` with the
   roles of $A$ and $B$ exchanged gives
   $\sum_{\delta\in\operatorname{supp} b} b_\delta\,(A.\mathrm{repr}\ B_\delta)_\gamma$.
4. For an unknown vector $b'$, the equation $E_1=a$ is equivalent, by
   invertibility of $A.\mathrm{repr}$, to
   $R+B.\mathrm{repr}^{-1}(b')=A.\mathrm{repr}^{-1}(a)$, hence to
   $$
    B.\mathrm{repr}^{-1}(b') = A.\mathrm{repr}^{-1}(a)-R,
   $$
   and, by invertibility of $B.\mathrm{repr}$, to $b'=b$. Each step is an
   equivalence, so this is both existence and uniqueness.
5. By `expansion_eq` the $A$-expansion of $E_0=A.\mathrm{repr}\ R$ is the
   value of $R$ on the test, which is the weighted sum of the values of the
   $t_p$.
6. By `expansion_eq` the $B$-expansion of $b$ is the value of the residual
   $A.\mathrm{repr}^{-1}(a)-R$ on the test, which is the difference of the
   $A$-expansions of $a$ and of $E_0$.
7. For either branch, `expansion_injective` gives the equivalence of
   equality on all tests with $E_\epsilon=a$.
8. By `expansion_eq` the $B$-expansion of $b$ is the value of the form
   $B.\mathrm{repr}^{-1}(b)$. The stable basis hypothesis, applied to this
   form, identifies annihilation of $\ker q$ with membership in the span of
   $\{B_\delta:\delta\in s\}$. `Module.Basis.mem_span_image` turns
   membership into the inclusion of the support of
   $B.\mathrm{repr}(B.\mathrm{repr}^{-1}b)=b$ in $s$. An index outside $s$
   then cannot lie in the support, and conversely vanishing outside $s$
   gives the inclusion.

All sums in the proof are finite sums over supports of finitely supported
vectors; no finiteness of $\Gamma$, $D$ or $P$ is used.
