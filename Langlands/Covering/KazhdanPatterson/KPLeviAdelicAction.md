# Tame Hecke operators in an adelic Hilbert realization

`AdelicUnitaryAction` consists of an action of the adelic cover by bounded
complex linear maps with norm preservation and continuous orbits. The
finite-place twisted embedding is continuous in the local splitting topology
by the homeomorphism in `isHomeomorph_twisted` and continuity of the local
inclusion. Its image and centralizer generate the adelic cover as a product
by `exists_eq_localCommutant_mul_localEmbedding` and the local equivalence.

`AdelicUnitaryAction.letter` integrates a standard power test or its
conjugate inverse via the twisted embedding. Here the local Haar measure is
`Measure.haar` for the topology of the tame splitting. The covering group
has trivial modular character by `kpCover_modularCharacter`, so this measure
is inversion invariant. `TraceFormula.integratedIsometricAction_conjInv`
gives `letter_adjoint`.

`letter_of_action` passes from `HasTameSectionAction` on all translated
slices to a scalar action on a vector in a `KPSectionRealization`. The
section condition can be any predicate implying right level invariance
and the integral identities for every Haar measure. This lets one apply
`KPSectionRealization.hecke_of_slice` to the corner test.

For a genuine discrete Levi summand, `IsFixedAt` requires the normalized
section law and spherical level on each slice translated by an element
centralizing the local factor. The lemma `fixed_rightAt` extracts right
invariance from this condition on a slice.
