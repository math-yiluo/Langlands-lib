# Hilbert realization of a bottom factor

`RealReductiveGroup.IsHilbertBottomFactor Δ η F` requires a finite-dimensional
irreducible Hilbert representation whose canonical Harish-Chandra module
has a bottom vector of weight $η$ for the positive system $Δ$. Thus the vector
is nonzero, all weights differ from $η$ by nonnegative integral combinations
of positive roots, and the weight space at $η$ is the line it spans. This
packages the finite tensor factor used in downward translation. There is no
unitarity condition on this factor.

The following results derive a realization of this kind from the algebraic
bottom factor in `CompactCartanTranslationProduct`.

* `GKModule.exists_irreducible_admissibleModel` realizes an irreducible
  joint module on a group of inner type by an irreducible admissible Hilbert
  representation in any prescribed carrier universe. Choose a minimal
  parabolic pair and apply `algebraicSubquotientTheorem` and its Hilbert
  globalization. Algebraic irreducibility passes to the topological model by
  admissibility. Second countability and irreducibility give separability,
  so an isometric change of Hilbert space gives the requested universe.
  Transport of Harish-Chandra modules identifies the canonical actions.
* `HilbertRepresentation.finiteDimensional_of_equivalent` uses the density of
  the smooth compact-finite vectors. If their space is linearly equivalent to
  a finite-dimensional space it is closed, so it fills the Hilbert space.
* On a connected group of inner type with a compact Cartan,
  `RealReductiveGroup.exists_hilbertBottomFactor_of_irreducible` applies both
  results to a finite-dimensional irreducible joint module with a bottom
  vector. The equivalence carries the vector to a nonzero weight vector
  killed by the negative root spaces. It is cyclic for the Lie action by
  `finiteDimensionalCyclicLieSubmodule_eq_top`. The weight bound and
  multiplicity one then follow from
  `compactCartanWeightSpaces_of_cyclic_lowestWeight`.
