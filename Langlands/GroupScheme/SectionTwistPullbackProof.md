# Comparing twists after pullback

`sectionTwistPullback` proves `SectionTwistPullbackStatement`. The argument
uses the specific presentations of the action associated with Ngô §2.2.

For \(g:X\to Y\) over \(C\), regard a test \(V\to X\) also as a test over
\(Y\). A point of a restricted group then gives a point of the original
group by the comparison of iterated pullbacks. The first projection formula
for this comparison proves `project_left`. The analogous calculation for
the map of a quotient object uses `QuotientObject.restrict_fst` and gives
`value_project`. Applying the parameter equation over \(Y\) to the projected
universal point of the restricted torsor proves `restrict_parameter`.

The section operator evaluates the extension at a pair consisting of a
section group element and a point in the scheme with action. The preceding
two calculations identify both projections of this pair. Thus evaluation
commutes with changing the test scheme (`operator_project`).

`SectionTorsorTwist.restrict` uses the restricted output and the pullback
of the product map. The product comparison preserves the isomorphism
obtained by adjoining the first projection. Testing on points over \(Y\)
proves equivariance and balance using `project_smul` and `operator_project`.
The descent equation follows by pulling back the original equation and
composing both sides with the same comparison of target schemes.

Finally `sectionTorsorTwistMap` applied to identity arrows compares this
presentation uniquely with the given twist over \(X\). Evaluating its
formula on the two product projections recovers the equation of morphisms
in the statement.
