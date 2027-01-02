# A chamber test on vanishing roots

Fix a real Cartan subalgebra $\mathfrak h$ and a subset $U$ of it.
`SameVanishingChamber U X Y` requires the real parts of $\alpha(X)$ and
$\alpha(Y)$ to have strictly positive product at every root vanishing on
all of $U$. In particular, it requires both evaluations to have nonzero
real part at each such root.

For a group of inner type, suppose $g$ normalizes $\mathfrak h$ and fixes
$U$ pointwise. If $X$ and $\operatorname{Ad}(g)X$ satisfy this chamber
condition, then `adjoint_eq_of_sameVanishingChamber` says that $g$ acts
trivially on $\mathfrak h$.

The argument reduces the condition to `adjoint_eq_of_root_signs` from
`CayleyCartanChamber`. Consider the space of real linear functionals on
Cartan forms which annihilate every form vanishing on $U$. For any root
nonzero somewhere on $U$, either the real or imaginary part of evaluation
at such a point belongs to this space and detects the root. Since there
are finitely many roots, avoidance of a finite union of proper subspaces
gives a single functional $y$ detecting all those roots at once.

For every Cartan form $\alpha$, its pullback by $g$ differs from it by a
form vanishing on $U$. Thus $y$ takes equal values on the two forms. Add to
$y$ a small positive multiple of real-part evaluation at $X$. For roots
vanishing on $U$, the perturbed signs agree strictly by the chamber
hypothesis. At all other roots the product stays positive by continuity.
Finiteness gives one perturbation that works simultaneously, as required
by the full chamber test.
