# Invariance of the nonstandard comparison under a change of Fourier data

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeComparison` proves
`nonstandardChange_of`:
$$
\texttt{WeilRootChangeStatement}\to\texttt{KernelChangeStatement}\to
\texttt{NonstandardChangeStatement},
$$
both hypotheses in universe `0`. The index assertion is
`NonstandardChangeGamma.gamma_change`. The comparison equivalence follows from
`comparison_of` applied in both directions.

## Measures

- `addHaar_eq_of_nhds`: two additive Haar measures on a second countable locally compact
  group that agree on all small open neighbourhoods of zero are equal. Compare them on the
  interior of a compact neighbourhood and use `isAddLeftInvariant_eq_smul`.
- `exists_torus_ratio`: the torus measures of two kernels on the same group differ on each
  regular torus by a positive real factor $c(x)$. The torus is a closed subgroup of the
  locally compact second countable group of rational points, so Haar uniqueness applies.
- `cartanExponential_smul`, `cartanExponential_unique`: the exponential charts scale with
  the measures. On a Cartan, with its module topology, they determine the additive Haar
  measure.
- `ratio_match`: suppose both pairs of kernels are compatible at $(x,y)$ along the same
  identification $e$. If $dt'_x=c_xdt_x$ and $dt'_y=c_ydt_y$, then $c_x=c_y$. The two
  Lie measures of the compatibilities satisfy $dV'=c_xdV$ on $\mathfrak t_x$ and
  $e_*dV'=c_y\,e_*dV$ on $\mathfrak t_y$. Evaluate on a set of positive finite measure.
- `det_match`: two automorphisms of corresponding Cartans intertwined by $e$ have the same
  determinant (`LinearEquiv.det_conj`).

## Orbit presentations

`orbitsTransport` carries an orbit presentation `Orbits G C` along an equivariant linear
automorphism $\tau$ to one of a set $C'$ with $\tau C\subseteq C'$ and
$\tau^{-1}C'\subseteq C$. `symm_equivariant` gives the equivariance of $\tau^{-1}$.

## Regularity of the transported toral point

`toralRegular_transport`. Let $x_0$ be regular with `AtTorus D g x₀ X`, $X$ regular, and
`AtTorus D g (τ x₀) X''`. Then $X''$ is regular. `WeilRootChangeStatement` at $x_0$
provides a chart and a tangent $t'$ representing $\tau x_0$ whose root values are units.
Through the root bijection of `exists_root_equiv`, $X''(\alpha_j)$ is the chart value of a
root at $t'$, hence nonzero.

## Proof of `comparison_of`

Assume the comparison for $(P,Q)$. Fix a regular toral point $X$ with nonempty classes
$C_A(X)\ni x_0$ and $C_B(j_*X)\ni y_0$, orbit presentations $D,E$ and a corresponding pair
$(z,w)$. The existence of presentations does not depend on the kernels.

1. `KernelChangeStatement` gives $\tau_A,\tau_B$, the factors $r_A,r_B$ and
   $$
   \widehat i_{P'}(x,z)=\frac{c_A(z)r_A(x)}{c_A(x)r_A(z)}\,\widehat i_P(\tau_Ax,z),
   $$
   and similarly on $B$, with the torus ratios $c_A,c_B$ of `exists_torus_ratio`.
2. At every compatible pair $(x,y)$, uniqueness of the identification,
   `NonstandardChangeGamma.intertwine`, `ratio_match` and `det_match` give
   $c_A(x)=c_B(y)$ and $r_A(x)=r_B(y)$. Hence all coefficients in the two sums equal
   $\kappa=\frac{c_A(z)}{r_A(z)}\frac{r_A(x_0)}{c_A(x_0)}$.
3. The identification at $(x_0,y_0)$ provides $X''$ with `AtTorus A g (τ_A x₀) X''` and,
   by the intertwining, `AtTorus B h (τ_B y₀) (j_* X'')`. `class_transport` in both
   directions identifies $\tau_A C_A(X)=C_A(X'')$ and $\tau_B C_B(j_*X)=C_B(j_*X'')$, and
   $X''$ is regular. The transported presentations $\tau_AD,\tau_BE$ are presentations of
   these classes.
4. The comparison for $(P,Q)$ at $X''$ gives
   $\gamma(P)\sum_i\widehat i_P(\tau_AD_i,z)=\gamma(Q)\sum_j\widehat i_Q(\tau_BE_j,w)$.
   Multiply by $\kappa$ and use $\gamma(P')\gamma(Q)=\gamma(P)\gamma(Q')$ with
   $\gamma(P)\ne0$ (`weil`) to obtain the comparison for $(P',Q')$.

J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §3.2,
displays the factor $r(x)$ on p. 163 and identifies the determinants on corresponding
Cartans on p. 164. The [density calculation in `Change`](Change.md#reading-the-normalization)
gives the coefficient $c(z)r(x)/(c(x)r(z))$ in step 1. Passing to the new self-dual
measure at $z$ divides by $r(z)$, and the two torus measure changes contribute
$c(z)/c(x)$. Step 2 uses the nonstandard measure convention of Waldspurger,
*L'endoscopie tordue n'est pas si tordue* (15 May 2006), §1.7, pp. 13–15 and §3.10, p. 39.
