# The ordinary discriminant in the matching equation

Langlands and Shelstad, *On the definition of transfer factors* (1987), §3.6,
define factor IV as a quotient of positive square roots, computed with the
absolute value of the ground field. `TransferFactor.deltaIVOf` uses their
product over all roots. The orbital integral convention in `Transfer.deltaIV`
uses the determinant of $1-\operatorname{Ad}(p)$ on the Lie algebra modulo
its kernel. `OrdinaryDiscriminantStatement` states the comparison.

Let $F$ have characteristic zero and let $K/F$ be a field extension.
`Presentation K p i t` uses two connected reductive groups $G,G_0$ over $F$,
a maximal torus $i:T\to G_0$ split over $K$, and $t\in T(F)$ such that
$\alpha(t)\ne 1$ for every root over $K$. It requires an isomorphism
$G_K\simeq (G_0)_K$ taking $p$ to $i(t)$ over $K$. This includes the
composite of an inner twist and a conjugation carrying the element to the
chosen torus whenever both are defined over $K$.

* For a semisimple $p$ in the ordinary case, the moving determinant maps to
  $\prod_\alpha (1-\alpha(t))$ in $K$. The positive square root of its
  absolute value equals `TransferFactor.weylDiscriminant` for every absolute
  value on $F$. The moving determinant accounts for the nonzero weights of
  the adjoint representation, each root occurring once. Reversing the
  subtraction in every factor changes the product by a sign, which disappears
  under the absolute value. This also explains why the root product used in
  `TransferFactor.descend` has a preimage in $F$ here.
* Over a nonarchimedean local field take regular points $p$ on $G$ and
  $\delta$ on the auxiliary group $J$, with ordinary actions on $G$ and $H$.
  Given a torus map $f:T_H\to T$, use presentations at $f(\gamma_H)$ for
  $p$ and at $\gamma_H$ for the projection of $\delta$ to $H$. Then
  `Transfer.deltaIV` equals the complex image of `TransferFactor.deltaIVOf`
  for the residue-normalized absolute value. The denominator uses $H$.

The statement concerns the discriminant alone. It requires the presentations
and imposes no admissibility condition on the torus map beyond the stated
point conditions. It gives no criterion for matching or for the other factors.
