# Patching the defect from equisingular expansions

`Twisted.TwistedPatchingStatement` gives a conditional construction on a
nonarchimedean twisted Levi. The sign of the defect is the endoscopic
integral minus the invariant integral. The comparison map $\theta$ has to
give this difference on strongly regular evaluations outside a compact
set of Levi parameters, which may depend on the test class.

## Local inputs

`StableCoordinates` uses a `StableClassParameter` with nonempty fibres,
rational orbit representatives and a locally constant factorization of
height. On semisimple points equality of parameters is equivalent to
geometric conjugacy. This identifies the exceptional fibres with the
classes in `Admissible`. The dimension assertion provides the finiteness
field of `StableCoordinates.centre`.

For each Levi parameter, `Expansions` requires an ambient centre and
`GermRows` for the two centres. These include the incidence of the
centres, two expansions on the equisingular subspace, lower terms with
their induction data, and comparison of the top germs away from the
exceptional set. Both local induction hypotheses are explicit. The
statement also assumes the support, detection, equisingular and germ
assertions in the twisted setting and the general detection and evaluation
assertions for orbital charts. Existence of these coordinates, expansions
and exterior comparison is outside this implication.

## Result

On the indicated test subspace the map `epsilon` recovered from regular
values satisfies `Epsilon.Realizes`. Its regular values determine it
uniquely. It gives the defect under each compatible evaluation on the
geometric span, differs from $\theta$ by a linear compact correction, and
admits linear almost compact representatives with a compact open subgroup
of bi-invariance for each test class. On distributions over one fibre the
component at its height suffices. For every geometric distribution the
family of component functionals has finite support and its sum computes
the defect.

This is a derived form of the geometric steps of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4(1)–(5),
pp. 975–977. The intermediary between expansions and patching is the span
of regular evaluations near a fibre. For the underlying local spaces and
germs see vol. 1, II.2.3, pp. 262–263 and II.2.6, pp. 267–268. The
comparisons used in VIII.4.4 involve II.1.16(i), II.2.7 and III.8.5.
