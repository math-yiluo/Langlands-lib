# Compact actions on the Harish-Chandra space

`VoganLieResolution.compactUnitaryForm` equips the compact Lie algebra action
on the smooth compact-finite subspace of a unitary Hilbert representation
with the form used in `VoganLieHermitian`. This is an internal application of
the differentiation and compatibility properties of the Harish-Chandra module.

For a compatible pair the span of the compact orbit of a vector is finite
dimensional. Every vector in that span has orbit span contained in it.
`IsGKModule.lie_mem_orbitSpan` therefore gives invariance under the compact
Lie algebra, proving `compact_locallyFinite`. Specializing to the canonical
Harish-Chandra action gives `hilbertLie_locallyFinite`.

For a real Lie algebra vector, differentiating unitarity gives skew symmetry
on the smooth vectors. The complex inner product is conjugate linear in the
first variable, so tensor induction gives the adjoint identity with the
negative of complex conjugation on the whole complexified Lie algebra.
Restricting to the compact subalgebra identifies this conjugation with
`Zuckerman.compactConj`. The finite-dimensional orthogonal complement argument
of `VoganLieHermitian` now gives `hilbertLie_hasDisjointSubspaces`.
