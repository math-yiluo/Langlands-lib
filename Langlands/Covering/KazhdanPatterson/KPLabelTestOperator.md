# Finite and infinite tests on a labelled part of the KP discrete spectrum

`kpLabelTestOperator` acts on the automorphic quotient's full $L^2$ space.
Choose homomorphisms from a finite part and from the infinite general linear
group into the cover, and assume orbit continuity along the selected local
maps and the infinite map. Choose a set of summands, a real label on
subspaces and a value $t$. On the closed sum of the genuine discrete
summands with label $t$, use the outside level projection followed by the
infinite integrated test and the product of the selected finite Hecke
operators. Extend by zero on the orthogonal complement.

The construction combines `KPDiscreteLabelSpace` and `KPFiniteLevelKernel`.
The following properties follow from those modules and the functoriality
of integration.

* A restriction of the infinite action to an invariant subspace is unitary.
  The orbit maps are continuous in the subtype topology, and norm preservation
  gives joint continuity by `MultiPlace.continuous_unitaryAction`.
  Consequently a selected summand's inclusion intertwines the integrated
  kernels by `kpIntegratedKernel_intertwine`.
* The image is discrete and genuine. If the outside level commutes with the
  selected finite groups and the infinite image commutes with the finite
  image, the output is fixed by the outside level. This follows by applying
  `kpLevelTestOperator_fixed` before the inclusion into $L^2$.
* Also suppose the selected finite groups commute pairwise at distinct
  places and have the indicated locally profinite topologies. Trace class
  follows from Hilbert–Schmidt smoothing on vectors fixed by each joint
  level obtained by adjoining compact open subgroups at the selected places.
  Apply `kpLevelTestOperator_traceClass` and preserve trace class under the
  extension. This is a sufficient condition and supplies no estimate of the
  Hilbert–Schmidt norms.
* For a pairwise orthogonal family of irreducible subrepresentations the
  diagonal trace weight at a genuine discrete summand vanishes for a different
  label. For the chosen label it is the trace of the compression by the
  summand's inclusion, by `kpDiscreteTraceWeight_label`.
