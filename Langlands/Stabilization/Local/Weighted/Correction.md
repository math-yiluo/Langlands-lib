# Root factors for the modified integral

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, printed p. 194, gives the following construction before
formula (1). Write $\gamma=u\eta$ with semisimple part $\eta$. Represent
roots by vectors for a compatible inner product, so that restriction to
$\mathfrak a_{\tilde M}$ is orthogonal projection. In `projectedRho` take
`a` to be this subspace, `roots` the full root set of $A_{M_\eta}$ in
$G_\eta$ and `ρη β` the coefficient $\rho^{G_\eta}(\beta,u)$ of II.1.4.
For each nonzero restricted root the result is

$$
\rho^{\tilde G}(\alpha,\gamma)
 = \sum_{\beta_{\tilde M}=\alpha}
    \rho^{G_\eta}(\beta,u)_{\tilde M}.
$$

For $t\in A_{\tilde M}(F)$ in general position take `b α` to be
`rootBase absF (α(t))` with the normalized absolute value of $F$.
Then $b_\alpha=|\alpha(t)-\alpha(t)^{-1}|_F>0$. Write $\lambda=i\Lambda$
as in `Langlands.LinearAlgebra.GMFamilies`. With `ρ` the preceding sum,
`rootCorrection` is $\exp(i\Lambda(\rho(\alpha,\gamma))\log b_\alpha)$
and `correctionFamily` gives

$$
r_{\tilde P}(\gamma,t;i\Lambda)
 =\prod_{\alpha>_{\tilde P}0}
   \exp\!\left(\tfrac i2\Lambda(\rho(\alpha,\gamma))\log b_\alpha\right).
$$

The image `restrictedRoots a S` counts each restricted root once, even
when several ambient roots restrict to it. Multiples that are distinct
roots occur separately. The definitions give the operations on the
indicated root data. They do not construct the centralizer coefficients
or assert the general-position interpretation at a zero base.

## Arthur's factors and the comparison product

For the original formula in II.1.2, p. 186, take `indiv` to be the
indivisible roots of $A_{M_\eta}$ in $G_\eta$, `ρArt β` to be
$\rho^{\mathrm{Art}}(\beta,u)$ and `coroot β` to be Arthur's
$\check\beta$. With these inputs `arthurCorrectionFamily` is

$$
\prod_{\alpha>_{\tilde P}0}\ \prod_{\substack{\beta\in\Sigma_{\rm ind}(A_{M_\eta})\\
                 \beta_{\tilde M}=\alpha}}
\exp\!\left(\tfrac i2\Lambda\!\left(
\rho^{\mathrm{Art}}(\beta,u)\check\beta_{\tilde M}\right)\log b_\alpha\right).
$$

The comparison in II.1.5, p. 195, uses
$r_{\tilde P}=c_{\tilde P}r^{\mathrm{Art}}_{\tilde P}$.
The internal definition `comparisonFamily` subtracts the projected
original coefficient from the modified coefficient before exponentiating.
This form comes from linearity of projection and the parameter and the
addition law for the exponential. It uses the same parameter $\lambda/2$
in both products.
