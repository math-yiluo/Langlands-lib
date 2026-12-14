# The simple wall zero of the split Cartan denominator

For a normalized real root triple with coroot $H$ and real root $\alpha$,
`splitWallDenominator` evaluates `cartanChamberDenominator` in the slice
based at $b$ with parameter $z+tH$, where $z\in\ker\operatorname{Re}\alpha$.
The exponential prefactor may use any complex linear form $\rho$.

Assume the Cartan is theta stable and the roots whose characters are one at
$b$ are exactly $\pm\alpha$. By the positive system and injectivity results in
[CartanSliceDiscriminant](CartanSliceDiscriminant.md), the negative letters
contain exactly one of these two roots, once. Comparing adjoint eigenvalues
with root characters proves `exists_unique_wall_letter`.

In `splitWallDenominator_simple_zero`, the corresponding factor vanishes at
$t=0$ for every $z$ because $\alpha$ is real. At $z=0$ the factor is
$1-\exp(t\beta(H))$ for $\beta=\pm\alpha$. Its derivative is nonzero since
$\operatorname{Re}\alpha(H)=2$. The proof separates that factor from the
finite product and applies the product rule. The other factors and the
exponential prefactor are all nonzero at the origin.
