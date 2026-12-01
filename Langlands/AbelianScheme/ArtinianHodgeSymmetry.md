# Equal ranks of the two Hodge terms over an Artinian local rational base

Let \(R\) be a local ring.

- `exists_free_iso_of_isLocallyFreeData`: a module sheaf on
  \(\operatorname{Spec}R\) with a locally free family of local generators is
  isomorphic to the free sheaf on the generators of any chart containing the
  closed point. Such a chart is the whole spectrum, because every point
  specializes to the closed point. The argument is the one of
  `exists_finiteFreeCotangentAtIdentity`, for an arbitrary module sheaf.
- `exists_hasRelativeDimension_artinian`: if \(R\) is Artinian, every abelian scheme
  over \(R\) has a relative dimension. The spectrum of an Artinian local ring is
  one point (`Ring.KrullDimLE.subsingleton_primeSpectrum`). A geometrically
  connected scheme over it is connected
  (`GeometricallyConnected.connectedSpace_of_subsingleton`), and
  `smoothConnectedRelativeDimension` applies.

Now let \(R\) be an Artinian local \(\mathbb Q\)-algebra, \(A\) an abelian scheme
over \(R\) of relative dimension \(g\), and \(U\) a finite affine cover.

- `finrank_closedForms_eq_of_hasRelativeDimension`: compatible closed one-forms
  have rank \(g\).
  - Relative differentials are locally free of rank \(g\)
    (`smoothDifferentialsFiniteLocalBasisRank`), and so is their pullback along
    the identity section (`pullbackFiniteLocalBasisRank`), the cotangent module
    at the identity.
  - Over the local base it is free on \(g\) generators. Its global sections then
    have a basis of \(g\) elements (`globalSectionBasis`).
  - Conclude with `finrank_closedForms_eq_cotangent`.
- `finrank_structureH1_eq_of_hasRelativeDimension`: the degree-one function
  cohomology has rank \(g\).
  - Extending scalars to the residue field \(k\) gives the structure cohomology
    of the special fibre (`structureH1ResidueEquiv`, `structureH1Equiv`), and the
    special fibre has relative dimension \(g\)
    (`hasRelativeDimension_baseChange`).
  - Its first structure-sheaf cohomology has dimension \(g\)
    (`fieldStructureSheafH1Dimension`).
- `finrank_closedForms_eq_finrank_structureH1`: **Hodge symmetry of ranks**. Both
  terms of the degree-one Hodge sequence have the same rank.
- `finrank_H1_eq_two_mul_structureH1`: degree-one de Rham cohomology has twice the
  rank of the function term, using the split Hodge sequence
  (`deRhamH1_finite_free_and_rank`).
