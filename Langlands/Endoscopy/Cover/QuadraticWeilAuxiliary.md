# Auxiliary cocycles of the quadratic relative Weil extension

Use the product topology on `Relative d u` over a nontrivially normed field.
Write $E=F[\sqrt d]$ and $j=j_u$ for the odd lift with $j^2=u$. The induced
dual torus is $(\mathbb C^\times)^2$, with odd elements interchanging the
coordinates. The formulas below use the first coordinate for the chosen
embedding of $E$. This computes the auxiliary twist and its contribution to
the comparison of Langlands and Shelstad, *On the definition of transfer
factors*, §§2.6 and 3.5, in the model of `EndoscopicSL2Aux` and
`EndoscopicSL2Weil`.

For a continuous character $\eta$ of $E^\times$ and $b\in\mathbb C^\times$,
`inducedTwistAt` is given by

$$
 r(y)=(\eta(y),\eta(\bar y)),\qquad
 r(yj)=(\eta(y)b,\eta(\bar y)\eta(u)b^{-1}).
$$

The proof uses the discrete parity coordinate and continuity of conjugation
for continuity, then checks the cocycle equation in the four parity cases.
At $b=1$ this gives `inducedTwist`. The general cocycle is its conjugate by
$(b,1)$ with the indicated action on the second factor of the coboundary.

`auxiliaryCocycleEquiv` proves that these parameters describe all continuous
auxiliary cocycles uniquely. Restriction to the kernel followed by the first
projection gives `auxiliaryCharacter`. Applying the cocycle identity to
$jy=\bar yj$ determines the second coordinate on the kernel. The identity
$j^2=u$ determines the second coordinate at $j$ from $b=r(j)_1$.
The kernel-section decomposition now reconstructs the cocycle everywhere.
`auxiliaryCharacter_eq_iff` shows that equality with $\eta$ is equivalent
to conjugacy to the twist with parameters $(\eta,1)$.

For $N(x)=u/v$, pullback from $W_v$ to $W_u$ along `changeFlip` carries
$(\eta,b)$ to $(\eta,\eta(x)b)$. Indeed the kernel is fixed and the new
value is read at $xj_v$. For nonsquare $d$ and χ-data, the inverse comparison
on the kernel takes the form

$$
 (\operatorname{chiValue}(y)r(y)_1)^{-1}
   =\chi(y/\bar y)^{-1}\eta(y)^{-1}.
$$

`auxiliaryCharacter_thirdTwo` applies `thirdTwo_eq` to the restricted
character. In particular the freedom in the odd coordinate has no effect
on this term.
