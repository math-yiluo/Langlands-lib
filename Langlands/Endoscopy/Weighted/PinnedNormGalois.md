# Root values at the torsion part and the Jordan product

The geometric correction of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§1.10–1.11 and §2.1, enters the rationality condition
on the endoscopic argument. We use orbit norms as in Waldspurger,
*L'endoscopie tordue n'est pas si tordue, intégrales orbitales*,
May 2006 manuscript, §3.3, pp. 27–28. The fields defined by root
stabilizers and the explicit factors over orbits of indivisible
restricted roots are those of Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.2.2, p. 30 and pp. 32–33.
This module checks that the norm evaluations still belong to those fields.

Use a frame torus over a nonarchimedean local field of characteristic
zero. The chosen pinning correction is for the twisted Levi model.
For a point \(z\) on the geometric frame torus whose image satisfies
the twisted rationality condition `RationalH`, `discrepancy` identifies
the image of \(\sigma(z)z^{-1}\) on the reference quotient torus with
the projected cocycle. Apply the endoscopic torus inclusion, use the
frame conjugation and cancel the group argument. The remaining element
is central, so conjugation fixes it. The inclusion is injective.

For an `OrbitMatch` at the torsion point and a geometric root chart
using the same character coordinates, `invariant` proves stabilizer
invariance of the norm values on \(z\). Transport the discrepancy and
use `PinnedNormCenter` to obtain value one. `evaluate_value` identifies
evaluation with the Galois-equivariant evaluation on geometric points,
giving the desired fixed value. If the full argument satisfies
`RationalH`, its torsion part satisfies it as well because the unipotent
factor is Galois-fixed and the correction is central. Thus the argument
applies to both the torsion point and the product with the given frame
exponential.

`evaluations` applies `DiagramRootValues` over any Galois intermediate
splitting field in the separable closure. The resulting `Evaluations`
uses one set of root orbits for the torsion and group values. With the
same character coordinates, `product` expresses each group value as
the torsion value times the value on the rational exponential. `order`
gives a common positive exponent prime to the residue characteristic
for the torsion values by applying the characters to the torsion
identity. With the orbit comparison, a lifted action, signed support
and ambient regularity, `regular` establishes regularity at the group
values for every family of factors of the prescribed root kinds.
