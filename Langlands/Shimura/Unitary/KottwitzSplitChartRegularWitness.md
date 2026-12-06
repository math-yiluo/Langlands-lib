# Regular orbital witnesses at split charts

`splitChartRegularOrbitalWitness` proves
`SplitChartRegularOrbitalWitnessStatement`. The witnesses supply
the regular orbital data used in the local matching of Kottwitz,
*On the λ-adic representations associated to some simple Shimura
varieties*, §5, pp. 662–663, near (5.2).

- The split class comparison gives one rational conjugacy class
  inside the regular ordinary stable class, with the reference
  point as representative. The split norm comparison gives one
  twisted conjugacy class when the norm fibre is inhabited, so any
  point in the fibre can serve as its representative. The empty
  fibre uses the empty family.
- At the reference point the proof chooses a bi-invariant
  centralizer Haar measure and its tangent volume by the compact
  Cayley box formula. It pushes forward the measure to every
  ordinary centralizer by conjugation. On the extension side it
  uses a conjugator that gives an exact norm and pushes forward
  by the resulting split point isomorphism. The transported bases
  give the same geometric tangent normalization and small-box
  volumes.
- For each of the supplied ambient measures, the proof applies
  `compatibleMeasureExists` with the transported centralizer
  measure at each point. The centralizers are closed subgroups of
  locally compact second-countable point groups. The resulting
  measures on the left coset spaces complete the two orbital
  measure profiles.
- The finite étale unit group from the upper matrix commutants
  and the multiplier represents the reference centralizer.
  The ordinary and exact-norm point isomorphisms transport this
  model to all points in their respective fibres. The group scheme
  is the same quasi-split torus in all models, and reflexivity
  supplies its étale inner-form predicates.
