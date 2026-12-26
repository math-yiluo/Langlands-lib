# Places for a nonstandard triple

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.5.6, pp. 697–699, impose four conditions on the finite set of places
attached to a nonstandard triple. `GoodPlaces` uses the two groups of
`Endoscopy.Nonstandard.Triple` with pinnings over an algebraic closure of
the number field. The set includes every infinite place. Away from it the
groups are unramified, the rational root scales are units, and each group
satisfies
\[
p > [F_v:\mathbb Q_p]\, N(G)+1.
\]
Here `completionDegree` gives the full degree as in VI.5.6.

`threshold` applies `Conventions.waldspurgerN` from
[PrimeBounds](../Conventions/PrimeBounds.md) to the rank and dimension.
The definition follows Waldspurger, *L’endoscopie tordue
n’est pas si tordue*, §4.3, just before (3), manuscript p. 48. It is
the maximum of the dimension of the group and $\psi$ of its absolute
rank. The model uses the dimension of the Lie algebra and the rank of
the character lattice of a maximal torus respectively. Waldspurger's
local exponential estimate itself uses the ramification index.

`NonstandardPlacesStatement` first asserts that for $r>0$ the supremum
defining $\psi(r)$ (`Conventions.waldspurgerPsi r`) is the largest positive $m$ with
$\varphi(m)\le r$. We extend $\psi$ by zero at rank zero. The statement
then asserts that `GoodPlaces` persists under enlargement and that
any finite set outside which both groups are unramified can be enlarged
to satisfy all four conditions, even with an additional lower bound on
the residual characteristics. This auxiliary result concerns the choice
of places and leaves the existence of the initial unramified models as
a hypothesis.
