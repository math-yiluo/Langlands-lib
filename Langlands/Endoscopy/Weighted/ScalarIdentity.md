# Descent at one regular parameter

`ScalarDiagram.character_eq` identifies the ordinary endoscopic weights
under the equivalence of rational classes of a scalar diagram. The
extension degree is one modulo the order of the unramified quotient
group, so the parameter has its canonical lift, and one modulo the
ordinary scalar period.

Choose a toral representative \(X\) for the parameter. Its image under
the equivalence of separable closures represents the lifted parameter
by `UnramifiedStage.parameter_rep`. The two `IsCharacter` conditions
supply ordinary charts at these representatives, both evaluating the
same function `inverseValue` on the cocharacter lattice. Apply
`TorusAlignment.scalar_evaluation` to these charts. The scalar diagram
provides the comparison of separable closures, the conjugacy at the
pinned vector and the conjugacy of corresponding representatives.
Continuity is for the spectral topology on the unramified stage.

The diagram period is divisible by the ordinary period.
`ScalarDiagram.liftOfPeriod` thus supplies a scalar lift with the weight
comparison built in. This gives two reductions.

* In `equation_of_large_stages`, fix a regular parameter \(b\) and
  normalized families, with the characteristic prime to the Weyl group
  order. Choose a residue bound \(N\) and any positive additional modulus
  \(m\), both allowed to depend on \(b\). It suffices to prove the
  equation at the canonical lift in **one** scalar diagram at each
  unramified stage of residue cardinality above \(N\) with a supplied
  regular Cartan at infinity and degree one modulo each of \(m\), the
  quotient group order and the diagram period. Apply
  `equation_of_scalar_lifts` with the product of these moduli and the
  maximum of \(N\) and the number of roots. Above that maximum,
  `UnramifiedStage.infinityCartan` supplies the Cartan. At the other
  stages `scalarDiagram_nonempty` supplies a lift and no equation is
  required there.
* `standard_of_large` applies `standard_of_large_residue` with the proved
  weight compatibility. A uniform large-residue identity over the
  unramified stages, with a supplied Cartan, implies
  `StandardLocalIdentity` over the original field.

Both are reductions. The large-stage equations remain hypotheses.
