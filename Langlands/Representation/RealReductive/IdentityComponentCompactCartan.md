# Compact Cartans under passage to the identity component

The Lie algebras of a real reductive group and its identity component agree inside the ambient algebra. `identityComponentLieAlgEquiv` uses this identification and intertwines the adjoint actions of elements in the identity component. Taking the inverse image of a compact Cartan along this equivalence preserves nilpotence, self-normalization, and containment in the compact Lie algebra.

The compact Cartan subgroup is defined by the adjoint centralizer inside the identity component, so the two realizations have the same elements. Their normalizers in the identity component also have the same elements, and the conjugation kernels correspond because the centralizers do. `identityComponentCompactWeylEquiv` takes the resulting quotient isomorphism. It sends the class of a representative to the class of that same element in the ambient group.
