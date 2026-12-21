# The source grading from local orbital extensions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.2, pp. 76–78, filter by vanishing constant terms above the given
split-center dimension. This module gives sufficient conditions for
`Layers.SourceGrading` on the source of a `LocalFamily`. It treats proper
Levis, with degrees given by the grading. The cuspidal space at the ambient
level is handled separately in the filtered argument.

`SourceLevi.parameter` restricts an invariant continuous parameter along
the twisted Levi embedding. The embedding is continuous by the parabolic
product chart, and the Levi conjugation law gives invariance.
`Grading.SourceGerms` asks for the following local extensions on a
zero-dimensional parameter space. For each representative and each class
in its specified cuspidal submodule, around every parameter there is an
ambient class whose orbital evaluations agree with that class on the common
regular points. On the same neighborhood it must give zero on the other
representatives of that degree and on all higher Levis. This formulation
requires a neighborhood valid simultaneously for the prescribed points
over it. It isolates the geometric neighborhood and extension input behind
(3) on p. 78. No construction of those neighborhoods or extensions is
asserted here.

`Grading.liftOne` indexes the equations by a disjoint sum of common regular
points, retaining all repetitions. Only the distinguished summand needs a
support bound, obtained by applying `OrbitParameter.support` on the Levi.
After `OrbitParameter.glue`, parabolic descent and separation on the common
regular locus identify each constant term. `Grading.lift` adds these lifts
for the finitely many representatives in a degree. At each such
representative only its own summand contributes.

`Grading.SourceGeometry` assumes finiteness of the representative set,
coherent ambient orbital measures and coverage of common regular points
by rational conjugation from representatives of the same degree. It also
requires a sufficient test for membership in each specified Weyl-invariant
cuspidal submodule. The test consists of vanishing on points conjugate to
higher Levi points and the inverse character law for ambient conjugations
between common regular points of the same Levi. These are conditions on
Levi evaluations, independent of the existence of lifts.

`Grading.sourceGrading` uses the row laws, including discriminant invariance
and common regular separation. By normalized parabolic descent, comparison
of two constant-term evaluations reduces to `Source.eval_conj`. Thus the
leading terms pass the cuspidality and invariance test. If the representative
terms vanish, coverage and separation force all terms of that degree to
vanish. Together with the finite sum construction this proves the three
properties of the source grading under the stated hypotheses.
