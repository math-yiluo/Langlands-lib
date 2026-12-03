# Stalks of higher classical direct images

Let \(X\) be a scheme locally of finite type over \(\mathbb C\), \(R\) a
commutative ring, and \(F\) an ordinary sheaf of \(R\)-modules on \(X(\mathbb C)\).
For any nonnegative degree \(q\), apply `directImage` to the chosen
injective resolution of \(F\). Its degree-\(q\) homology in étale sheaves
computes `higherDirectImage`. `higherDirectImagePresheaf` computes
homology of the same complex after forgetting the sheaf condition. Stalks
on sheaves are computed by the same filtered colimits as stalks on
presheaves. Both stalk functors are exact for module coefficients. The
homology comparison for these exact functors gives
`higherDirectImageStalkIso`.

`EffacedAtComplexPoints` expresses local vanishing of presheaf sections.
For each section over an étale object and each lift of a complex point
to the object, it requires an étale refinement through which the lift
factors and on which that section restricts to zero. A presheaf stalk is
a filtered colimit of the sections on such neighborhoods. Every element
of the stalk has a representative in one of these modules and the
specified refinement makes its germ zero. `higherDirectImageStalkIso`
then gives vanishing on complex geometric stalks. The closed-point
argument in `ComplexPointsConservative` uses local finite type over
\(\mathbb C\) to detect zero étale sheaves by those stalks, giving
`isZero_higherDirectImage_of_effaced`.

In J. S. Milne, *Étale Cohomology* (1980), III §3, Lemma 3.15,
printed pp. 118–119 (PDF pp. 132–133, `milne-1980-etale-cohomology`),
positive-degree effacement gives higher direct image vanishing by
III §1, Proposition 1.13. `isZero_higherDirectImage_of_effaced`
formalizes this implication with effacement as its hypothesis.
