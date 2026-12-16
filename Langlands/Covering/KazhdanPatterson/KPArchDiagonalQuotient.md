# Upper entries on the left diagonal quotient

Write $G=\mathrm{GL}_k(\mathbb C)$, $T$ for the diagonal subgroup, and
$K$ for the unitary group. The map `upperCoset` takes the strictly upper
entries $z$ of an upper unitriangular matrix $u(z)$ to its left coset
$Tu(z)$. For any regular right invariant measure $\nu$ on $T\backslash G$,
`exists_integral_upperCoset` gives one complex scalar $c$ such that

$$\int_{T\backslash G} f(q)\,d\nu(q)
   =c\int f(Tu(z))\,dz$$

for every continuous right $K$-invariant complex function on the quotient.
The right side uses the product of complex Lebesgue measures. Both integrals
use the Lean convention of zero for a nonintegrable function. There is no
claim that $c$ is nonzero.

The zero measure case is immediate. Otherwise uniqueness up to scaling
reduces to the compatible quotient for Haar measures on $G$ and $T$.
The normalizer from `KPArchDiagonalCutoff` writes this quotient integral
as a Haar integral of $b(\alpha(g)) f(Tg)$. This function is right
$K$-invariant. Apply `exists_integral_torusUnipotent` to evaluate it in
positive diagonal times unipotent coordinates. At $g=\exp(t)u$ the
integrand is $b(t) f(Tu)$. The product integral formula for scalar
multiplication separates these variables and the definition of
`unipotentVolume` gives the upper entries. All measure and diagonal
factors are independent of $f$.
