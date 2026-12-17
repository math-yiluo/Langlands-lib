# Restriction to an endoscopic cameral cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.5, Proposition 2.5.1
and its proof on pp. 37–38, restricts equivariant torus points along the map
of cameral covers. This module constructs the split map on affine tests for
any root subdatum on common character and cocharacter lattices.

Write $B$ for the common toral algebra, $C_G=B^{W_G}$ and $C_H=B^{W_H}$.
The inclusion of Weyl groups preserves the action on characters, giving
$C_G\subseteq C_H$ by `transfer_action` and `invariants_le`. The functor
`transferTest` uses this inclusion to regard a $C_H$-algebra $A$ as a
$C_G$-algebra. On coordinate rings `transferRing` is the quotient

$$B\otimes_{C_G} A \longrightarrow B\otimes_{C_H} A.$$

On pure tensors it intertwines the two $W_H$-actions and commutes with
maps of test algebras. Additivity extends these identities to all tensors.
Applying the map to the units assigned to characters gives `transferFixed`,
the homomorphism on the fixed Weil functors.

For each root of $H$ choose a root of $G$ with the same root and coroot.
Their reflections correspond under the Weyl inclusion. Thus composition
with `transferRing` takes geometric points fixed by the former reflection
to points fixed by the latter, and the two root values agree. In particular
root value one is preserved. This proves `transfer_mem` and constructs
`transferRoot` on the subgroups of §2.4.5 in the root-value-one form of
`CameralRootCondition`. The square with the two inclusions commutes by
`transferRoot_inclusion`.

The construction concerns split functors. It does not establish the
regular-locus isomorphism, descent, or the identification with the
centralizers along the Kostant sections.
