# The signed root test for the unitary identity

`UnitaryRootsStatement` uses the root test of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1,
pp. 749–750. The absolute roots here are the characters of the actual
`EndoscopicTorus.OrbitRoot` evaluated on the frame torus. The condition
`entry` for $(i,j)$ says the character is $x_i/x_j$ on diagonal matrices.
The condition `positive` chooses $i<j$ for the upper triangular Borel.
The indices in the following table start at one. Lean starts at zero.

Write $(a,b)=(x_1x_2,x_1x_3)$ for the two coordinates on coinvariants.
On the fixed torus use $v=(t,u)$ for the diagonal matrix
$\operatorname{diag}(t,u,u^{-1},t^{-1})$. Its image on coinvariants is
$(tu,t/u)$. `positiveTable` records the orbit norm and the restriction
of each positive root as functions, so repeated pairs occur only once.
The pinned involution sends $(i,j)$ to $(5-j,5-i)$, and each orbit
contributes the product of its distinct characters.

| Positive indices in the orbit | Norm on coinvariants | Restriction | Norm at $(-1,1)$ |
| --- | --- | --- | --- |
| $(1,2),(3,4)$ | $b^2$ | $t/u$ | $1$ |
| $(1,3),(2,4)$ | $a^2$ | $tu$ | $1$ |
| $(1,4)$ | $ab$ | $t^2$ | $-1$ |
| $(2,3)$ | $a/b$ | $u^2$ | $-1$ |

No restricted root is twice another. Equivalently, `Root.Long` and
`Root.Short` both fail.
Thus `OrbitRoot.active` selects norm one. The full set of selected
restrictions (`selected False`) consists of $t/u$, $tu$ and their inverses.
The positive set (`selected True`) consists of $t/u$ and $tu$. They are
independent and their product is absent from the selected set, so both
are simple and the system is $D_2$.

The last clause applies to any representative carrying the indicated
Weyl action, in particular to the representatives specified by
`UnitaryActionStatement`. The action on the fixed torus applies $\sigma$
to the entries and, precisely when $\sigma(i)\ne i$ for $i=\lambda^2$,
inverts the second coordinate $u$. Thus the two positive simple roots
are exchanged on the outer coset. Preserving the positive chamber
allows this permutation.
