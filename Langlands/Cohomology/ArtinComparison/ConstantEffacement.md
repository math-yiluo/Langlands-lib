# Reduction of local effacement to finite constant coefficients

Let \(Y\) be a complex scheme locally of finite type, \(M\) a module over a
commutative ring \(R\), and \(y\) a complex point of \(Y\).
`ConstantLocalEffacementAt Y R M q y` says that every class in degree
\(q+1\) of the derived evaluation at the identity étale object, applied to the
constant sheaf \(M\) on \(Y(\mathbf C)\), is killed by restriction to some
étale object of \(Y\) with a complex point over \(y\). By
`cohomologyOnIdentityEtaleObjectIso` this derived evaluation is the
ordinary cohomology \(H^{q+1}(Y(\mathbf C), M)\).
`ArtinConstantLocalEffacementStatement` asserts this for all smooth affine
\(Y\), every \(R\)-module \(M\) with finite underlying set, every positive
degree \(q+1\) and every complex point. It is the case of constant
coefficients of the local vanishing of SGA 4, Exposé XI, Lemme 4.5 (printed
pp. 75–77, PDF pp. 78–80), in the positive-degree setting of
Théorème 4.4(ii), and of J. S. Milne, *Étale Cohomology* (1980), III §3,
Lemma 3.15 (printed pp. 118–119, PDF pp. 132–133), which concerns
\(H^i\) with \(i > 0\). Degree zero is excluded: for \(Y = \operatorname{Spec}
\mathbf C\) and \(M = \mathbf Z/2\), a nonzero constant section stays nonzero on
every pointed étale neighborhood.

`artinEtaleLocalEffacement_of_constant` proves that
`ArtinConstantLocalEffacementStatement` implies
`ArtinEtaleLocalEffacementStatement`, the local vanishing for finite locally
constant étale coefficients.

`affineEtaleLocalTrivializations_inverseImage` proves that the classical
inverse image of a finite locally constant étale sheaf satisfies
`HasAffineEtaleLocalTrivializations`: every pointed étale neighborhood of
a complex point is refined by a pointed affine étale object over whose
complex points the sheaf is the constant sheaf of a finite module. A pointed
neighborhood and an étale trivialization have a common refinement by their
fiber product, which is refined further to an affine étale object.
Analytification commutes with restriction and carries the constant étale
sheaf to the ordinary constant sheaf.

`effacedSectionOnEtaleObject_of_constantRefinement` kills a class over a
pointed étale object \(U\) once the coefficients become constant on a pointed
refinement \(W\) where constant classes are locally effaced. The
evaluation comparisons of `EtaleObjectRestriction` identify the class and its
restriction maps with those of the constant sheaf on \(W(\mathbf C)\).
`effacedAtComplexPoints_of_affine_trivializations` states the resulting
effacement for any classical sheaf with such trivializations, not only for
inverse images of étale sheaves.
