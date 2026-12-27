# Inertia and the vanishing root pair

Consider the normalization in a finite toral lift of the first affine
chart of the diagonal cover. Let $q$ be a maximal ideal and suppose that
the endoscopic discriminant has a simple zero at its contraction. Assume
that the order of the ambient Weyl group is invertible in the ground field.

* `FiniteLift.rootWall_of_simple` gives a vanishing endoscopic root at the
  reduction. For every such root $\alpha$, the vanishing endoscopic roots
  are $\pm\alpha$ and the integral value of $\alpha$ has a simple zero at $q$.
* `FiniteLift.inertia_reflection` identifies the character lattice action
  of every nonidentity inertia element over the cover with $s_\alpha$.
  `FiniteLift.exists_inertia_reflection` supplies such a root and element.

## Proof

`DoubleZeroAt` means membership in $q^2$ and nonmembership in $q^3$.
For Dedekind domains, extension of a principal ideal multiplies the order
at the contracted prime by the ramification index. Apply this to the
endoscopic discriminant. The index is two by `DiagonalQuadraticRamification`,
so the product of the integral endoscopic root values has a double zero at $q$.

By primality, some factor vanishes. For any vanishing root, its negative is
a distinct root in the integral root datum and also vanishes. Factoring out
these two terms shows that a third vanishing factor or a zero of order at
least two in either of the two terms would put the product in $q^3$.
This is the argument of `DoubleZeroAt.rootWall`.

The endoscopic Weyl group order divides the ambient one and remains a unit
in the residue field. Inertia fixes the reduction by `FiniteLift.inertia_fixes`.
Apply `ToralRootWall.stabilizer` to the endoscopic subsystem, using
`leviWeyl_sub` to view the lattice action in its Weyl group. The identity
case is excluded by the injectivity of `coverWeyl`. Finally the inertia
group is nontrivial by `FiniteLift.inertia_ne_bot_of_simple`.
