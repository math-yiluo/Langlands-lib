# Limits of the two Jordan periods

Fix an infinite place $w$, additive Haar measure $\sigma$ there, and additive adèlic Haar measure $\rho$ of field covolume one. Write $D$ for the standard compact subgroup in the determinant-norm-one group with Haar measure $\kappa$. For a test $f$ in the adèlic shear and compact variables, `jordanPrimitiveMass` is
$$
  \Lambda(f)=\int_D\int_{\mathbb A} \Psi_w f(x,k)\,d\rho(x)\,d\kappa(k),
$$
where $\Psi_w$ is the negative integral over the local open unit ball of the test at the dilated adèle.

The theorem `exists_jordanPeriodLimits` uses the common centralizer measures and the split truncation. Assume one-place additive cancellation for each ordinary Jordan test. For the anti-genuine cover test assume it for each scalar which is an $n$th power at $w$. There are constants $c,d$, independent of the two tests, with the following properties as the truncation parameter tends to infinity.

* The ordinary Jordan period tends to $c$ times the sum of $\Lambda$ on its finite family of adèlic tests.
* Subtract $d$ times `jordanLocalRemainder` from the covering Jordan period. The result tends to $c$ times the sum of $\Lambda$ for good Jordan indices whose scalars are global $n$th powers. The remainder is the sum of the twisted truncated idèle integrals over good indices whose scalars fail to be $n$th powers at $w$. No limit for this remainder is asserted here.

The common idèle orbit formula supplies the factor $d$ and eventual integrability of individual summands. Restriction to idèles turns the ordinary orbit into the adèlic test and the covering orbit into the adèlic test multiplied by its scalar character. This character is trivial at global powers, so both use the same archimedean cutoff limit. Its normalization times $d$ gives $c$. For a local power that is not a global power the character is trivial at $w$ and on the split subgroup, yet nontrivial on the norm-one idèles. The twisted cutoff limit therefore gives zero. Subtracting the remaining local nonpowers and summing these limits over the finite index sets gives the two formulas.
