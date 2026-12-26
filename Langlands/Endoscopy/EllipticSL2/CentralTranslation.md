# Central translation for elliptic SL₂

`torusMinusOne d` denotes the norm-one unit $-1$ in the quadratic algebra
$F[\eta]$ with $\eta^2=d$. It maps to $-I$ under the elliptic embedding.
`HasCentralSign ε f` requires $f(-x)=\varepsilon f(x)$, while
`HasTransferSign ε g` requires $g(-z)=\kappa_d(-1)\varepsilon g(z)$.
Both are eigenvalue equations. They make sense for arbitrary complex scalars.
For a character of the two-element center, $\varepsilon^2=1$.

## Factor

`matches_central_iff` shows that the substitution $(z,\delta)\mapsto(-z,-\delta)$
preserves the regular matching relation. It negates both traces and the
imaginary coefficient $y$ in $z=x+y\eta$. The ratio $\delta_{12}/y$
is unchanged, so `classSign_central` preserves the rational class sign.
Under `LocalClasses d`, `factor_central` gives

$$
 \Delta(-z,-\delta)=\kappa_d(-1)\Delta(z,\delta).
$$

On a matching pair use `factor_eq_entry`. The discriminant is unchanged and
multiplicativity takes $\kappa_d(\delta_{12})$ to
$\kappa_d(-1)\kappa_d(\delta_{12})$. Off the matching set both sides vanish.
This calculation uses the factor from Kaletha, *Lectures on the Stable Trace
Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, in the coordinates of
`Factors`. The central translation formula is a consequence of that model.

## Regular transfer

Each representative for $-z$ is the negative of the corresponding representative
for $z$. Since $-I$ is central, `groupOrbit_neg` moves this negation to the
argument of the group test. Thus `regularTransfer_central` gives

$$
 \mathcal T_{\rm reg}(f)(-z)
   =\kappa_d(-1)\mathcal T_{\rm reg}(x\mapsto f(-x))(z).
$$

The pinning parameter, lambda scalar and measures are held fixed. This formula
uses `regularTransfer`, with zero assigned at singular points by definition.
