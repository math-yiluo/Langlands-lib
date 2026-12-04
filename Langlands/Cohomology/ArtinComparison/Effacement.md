# The geometric effacement input to Artin comparison

## Statement

`ArtinEtaleLocalEffacementStatement` is étale-local effacement of positive
classical cohomology. Its scope is a scheme \(X\) over \(\operatorname{Spec}\mathbb C\)
whose structure morphism is smooth and quasi-compact, so \(X\) is smooth of
finite type over \(\mathbb C\). The coefficients are a commutative ring \(R\) in
`Type` and an étale sheaf of \(R\)-modules \(F\) satisfying
`IsFiniteLocallyConstantEtaleSheaf`, that is, étale-locally isomorphic to the
constant sheaf on a finite \(R\)-module. The classical coefficient is its
analytification `(inverseImage X R).obj F` on the complex points \(X(\mathbb C)\).

The data are a degree \(q + 1\) with \(q \ge 0\), a complex point \(x\), an object
\(U\) of the small étale site of \(X\) with affine underlying scheme, a lift \(z\)
of \(x\) to the complex points of \(U\) (an element of the fiber of
`complexEtalePoint X x` at \(U\)), and a class \(a\) of degree \(q + 1\) of the
right derived functor of `sectionsOnEtaleObject X R U` at the analytified
coefficient. The statement asserts an étale object \(V\), a morphism
\(f : V \to U\) and a lift \(v\) of \(x\) to \(V\) with \(f(v) = z\), such that the
derived restriction map `NatTrans.rightDerived (sectionsOnEtaleObjectMap X R f)`
sends \(a\) to zero.

The functor `sectionsOnEtaleObject X R U` is classical direct image followed by
evaluation on \(U\). By `cohomologyOnEtaleObjectIso` its right derived functors
are the ordinary cohomology of \(U(\mathbb C)\) with the restricted classical
coefficient. The restriction maps along morphisms of étale objects are derived
from the ordinary spatial restriction maps, as identified in
`EtaleObjectCohomology`. So the statement says that a class in
\(H^{q+1}(U(\mathbb C), F)\) dies on \(V(\mathbb C)\) for some étale \(V \to U\)
whose image contains the given point \(z\).

## Source

This is Lemme 4.5 of SGA 4, Tome 3, Exposé XI, printed p. 75 with its proof on
printed pp. 75–77 (PDF pp. 78–80, `sga4-1973-tome3-deligne-xvii-original-scan`).
For \(\xi \in H^q(X_{\mathrm{cl}}, F)\) and \(x \in X(\mathbb C)\), the lemma gives
an étale morphism \(X' \to X\) whose image contains \(x\) and on which \(\xi\)
vanishes. It is stated in the setting of Théorème 4.4(ii), printed p. 74
(PDF p. 77), where \(X\) is smooth over \(\mathbb C\) and \(F\) is a locally constant
torsion sheaf with finite fibers on \(X_{\mathrm{cl}}\). The Lean statement is
the lemma for each affine étale \(U\) over \(X\) and the restricted coefficient.
Such a \(U\) is again smooth of finite type over \(\mathbb C\). Only coefficients
analytified from finite locally constant étale module sheaves occur. These
have finite stalks, hence are torsion. See also J. S. Milne, *Étale Cohomology*
(1980), III §3, Lemma 3.15, printed pp. 118–119 (PDF pp. 132–133,
`milne-1980-etale-cohomology`).

## Consequences proved here

`exists_affineEtaleRefinement` shows that, for \(X\) locally of finite type over
\(\mathbb C\), every étale object \(U\) with a lift \(z\) of a complex point has a
refinement \(V \to U\) with affine \(V\) and a lift mapping to \(z\). It uses that
Mathlib's `Scheme.AffineEtale.Spec` is cover-dense for the small étale topology,
and that the fiber functor of the point `complexEtalePoint X x` is jointly
surjective on covering sieves.

`artinComparisonHigherDirectImage_of_effacement` derives
`ArtinComparisonHigherDirectImageStatement` from the effacement statement. Given
a section of `higherDirectImagePresheaf` over a pointed étale object, it first
restricts to an affine refinement. It then transports the section to derived
sections through `higherDirectImagePresheafEvaluationIso` and applies the
effacement statement. The naturality
`higherDirectImagePresheafEvaluationIso_naturality` and injectivity of the
evaluation isomorphism transfer the vanishing back to the presheaf. The stalk
criterion `isZero_higherDirectImage_of_effaced` then gives zero higher classical
direct images in every positive degree.

`artinCohomologyComparison_of_unit_and_effacement` combines this with
`artinCohomologyComparison_of_unit_and_acyclic`. Thus
`ArtinComparisonUnitStatement` and `ArtinEtaleLocalEffacementStatement` together
imply `ArtinCohomologyComparisonStatement`.
