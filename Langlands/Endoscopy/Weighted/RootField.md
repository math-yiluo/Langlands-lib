# The field of a torus character

In the explicit product of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.2, the individual characters of
root data are evaluated in fields attached to the roots. The following
construction concerns the field of a character of an algebraic torus,
such as a norm of a root. It also applies to a commutative group scheme
for which the indicated point and tangent constructions are available.

Let $T$ be defined over $F$, let $E/F$ be a field extension, and let
$\chi$ be a character of $T_E$. `torusCharacterStabilizer` is the subgroup
of $\operatorname{Aut}_F(E)$ fixing $\chi$ in the representation on the
character lattice. `torusCharacterField` is its fixed field in $E$. For a
finite Galois splitting field this is the usual field of definition of
$\chi$ within that extension.

`torusValue_galois` identifies the scalar extension of a rational point
with the affine point used in the Galois action on characters. The two
points have the same image under the pullback projection. Equivariance
of character evaluation on rational base changes gives
$(\sigma\chi)(g)=\sigma(\chi(g))$.

For the tangent version, assume that the structure map of $T$ is affine.
`torusDifferential_galois` works with dual numbers. The Galois test point
of the scalar extension of a rational Lie vector is obtained by applying
$\sigma$ to both coefficients and twisting the scalar structure of the
target algebra. To see this, apply the affine base change equivalence and
use fixedness of the extended Lie vector. Naturality of character
evaluation for this coefficient map then gives
$d(\sigma\chi)(X)=\sigma(d\chi(X))$ by taking the coefficient of $\epsilon$.

Thus `rootFieldValue` and `rootFieldDifferential` take values in the
same intermediate field. The construction uses no splitting hypothesis
on $T$ over that smaller field.
