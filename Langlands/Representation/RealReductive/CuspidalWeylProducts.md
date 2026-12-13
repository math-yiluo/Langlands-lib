# Changing the positive roots in the periodic factor

For a compact Cartan and finite positive system $P$ put
$D_P(X)=\prod_{\alpha\in P}(1-\exp(\alpha(X)))$, called `factor` in
`RealReductiveGroup.CuspidalWeyl`. The sign in the exponent is the one
left after cancelling the denominator of `IsDiscreteSeriesCharacterFormula`
against the discriminant. Compare Knapp (1986), Theorem 12.7, p. 436 and
Wallach, *Real Reductive Groups I* (1988), §8.7.3, p. 325.

`finite_system` presents a positive system defined by a regular element
as a finite set. For two such systems, `rho_change` uses the half-sum
identity from `CartanZeroDominantParameter`,
$\rho_Q-\rho_P=\sum_{\alpha\in Q\setminus P}\alpha$. Since every root
is analytically integral, `change_integral` transfers integrality of
$\lambda-\rho_P$ to $\lambda-\rho_Q$.

`factor_change` proves
$$
 \exp((\rho_Q-\rho_P)(X))D_P(X)=(-1)^{|Q\setminus P|}D_Q(X).
$$
Keep the common factors and pair the remaining roots by negation. Each
new positive root contributes the identity
$e^z(1-e^{-z})=-(1-e^z)$.

`factor_disc` evaluates `weylDiscriminant_eq_rootProduct` on $t=\exp X$.
The root characters are the exponentials of the roots. Every root is
purely imaginary here, so $D_P(-X)=\overline{D_P(X)}$. The discriminant
is therefore nonnegative and its absolute value equals $D_P(X)D_P(-X)$,
including at singular points.
