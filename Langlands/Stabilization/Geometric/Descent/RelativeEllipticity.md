# Ellipticity and torsion in the relative character module

For a morphism $i:I\to G$ of connected reductive groups over a number field,
write $R$ for the kernel of its map on fundamental groups. By
`Parameter.Relative.elliptic_iff`, `Singular.IsElliptic` is equivalent to
all Galois-fixed elements of $R$ being torsion in $\pi_1(I)$. This is the
condition in `Parameter.tamagawa_order`. The criterion also proves singular
ellipticity from an `EllipticPresentation` of a point with connected reductive
full centralizer (`of_presentation`).

The argument works with possible torsion. `relative_open` gives finite Galois
image on $R$ because the kernel of the action on $\pi_1(I)$ is open and acts
trivially on $R$. For any finitely generated integral module with finite image,
`forms_iff_torsion` uses the norm operator on that finite quotient. Composing
an integral form with the norm makes it invariant. If all invariant forms vanish,
all forms on the torsion-free quotient vanish on a fixed vector after multiplication
by the group order. Integral duals separate points of that quotient, proving the
forward implication. Conversely, if invariant vectors are torsion, any invariant
form kills the norm of every vector. Its value times the group order is then zero.

`fixed_components` applies the evaluation test of
`Elliptic.TorusVariationProof.component_eq_one_iff` on $R$. Every element of
$R$ is killed by every invariant integral form, so only the identity character
lies in the identity component. Finiteness follows from `componentDuality`.
`componentEquiv` packages the resulting isomorphism from the fixed relative
characters to their component group.
