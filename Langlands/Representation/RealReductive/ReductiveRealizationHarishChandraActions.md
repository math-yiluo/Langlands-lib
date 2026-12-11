# Harish-Chandra actions under equivalences of linear realizations

Suppose a topological group equivalence identifies two linear realizations in
one real algebra. `RealReductiveGroup.complexLieAlgEquivOfToUnitsEquiv` extends
the identification of real Lie algebras by complex scalars. On pure tensors,
compatibility with the complex adjoint actions follows from compatibility
with the real adjoint actions. Additivity gives the identity on the whole
complexification.

When the involutions agree, `harishChandraSpaceEquivOfToUnitsEquiv` identifies
the carriers of the Harish-Chandra spaces before and after the Hilbert action
is pulled back. The equivalence sends each vector to the same underlying
Hilbert vector. The compact action identity follows by comparison with the
Hilbert action on both sides. For a real Lie algebra direction the two
actions are the derivatives of the same orbit along corresponding
exponentials. Complex linearity extends the identity to the complex Lie
algebra. These comparisons apply to any actions satisfying
`IsHarishChandraModuleOf`.
