# Eigenvalue bounds through the geometric filtration

`maximal_unitDisc_of_sourceCuts` passes from the normalized Jacquet bounds on the source intersections to the maximal Jacquet modules of normalized induction, including any isomorphic realization.

Two elementary facts suffice to control the filtration.

* For a central test element in the inducing Levi that commutes with the ambient Levi, evaluation on induced functions intertwines its action with the inducing action. The normalized covariance factor is one by centrality. This is the evaluation calculation of `KPLeviJacquetCentralPolynomials`. Evaluating an eigenvector at a point where it is nonzero preserves its eigenvalue.
* A nonzero eigenvector of an operator preserving a finite filtration has nonzero image in some graded piece. Induct on the upper step containing the vector. The kernel of the graded projection is the preceding step, by `CentralEigenspaceSplitting.gradedProjection_eq_zero_iff`. If the image survives, equivariance gives the same eigenvalue on the quotient.

Apply `kpLeviGeometricLemma` with the full set of ambient roots. The maximal test element is central in the target Levi and belongs to every standard Levi because its projection is diagonal. For each graded piece, the source intersection has root set `vanishingRoots` by the membership description of that Levi. Conjugation by the inverse of the Weyl lift takes the test into its centre. Projecting the conjugate permutes the entries of the diagonal by the minimal representative. This is precisely the test in `HasDiscOnSourceCuts`. Evaluation handles induction on the graded piece, and the filtration argument gives the bound on the entire target Jacquet module. The shape isomorphisms for normalized induction and Jacquet restriction identify this bound with the genuine representation formulation.
