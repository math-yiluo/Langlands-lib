# Propagating commutator invariance

For a complex function on adelic general linear group points, `KPOutsideCommutatorInvariant` asks for invariance under right multiplication by each single-place commutator away from a given finite set of places. Its theorem `global` deduces invariance under all adelic commutators assuming continuity and left invariance by rational points.

Conjugating the local entries gives left invariance at each of the same places. A commutator on the left therefore has the same effect as its truncation to the exceptional set. Indeed, adding any finitely many places leaves the function value unchanged by induction, and finite truncations converge to the original element. Truncation commutes with forming commutators by inspection at each place.

For two rational elements the truncated commutator now acts trivially by left rational invariance. Apply `kpMixedApproximation` to each argument in turn, using continuity of multiplication and inversion. This gives invariance for all truncated commutators and hence all commutators on the left. A final conjugation gives the right invariance. The argument applies independently of any spectral decomposition.
