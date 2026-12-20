# Evaluating the comparison on a torsor

`sectionTorsorAction` proves `SectionTorsorActionStatement`. Fix a point
\(x\) over the chosen parameter. `operator_formula` expresses evaluation
as a composite on points of group schemes. The parameter equality identifies
the two ways to view the test scheme over the parameter space. After this
identification apply the comparison, the inclusion of the stabilizer,
and the base change equivalence on points of the ambient group. This gives
the identity and multiplication laws. Membership in the stabilizer shows
that evaluation fixes \(x\). Naturality follows from `sectionValue_naturality`,
and the assumed equivariance gives the conjugation formula.

For a torsor point \(t\) take \(x=\phi(t)\). Acting by evaluation preserves
\(\phi\) since \(\phi\) is equivariant and the evaluated element fixes
\(x\). This makes sequential evaluation use the same \(x\), proving the
action law. The conjugation formula gives commutation with the ambient
group action. Naturality lets us evaluate on the two projections of the
product to obtain the action morphism. The formula on those projections
also proves uniqueness.
