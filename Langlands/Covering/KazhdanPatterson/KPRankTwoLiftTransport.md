# Local topology and change of representation in the lifting relation

These lemmas address two choices in `KPRankTwoLiftRigidityStatement`.

* `kpLocalTopology_eq` identifies two topologies making a given function
  from a fixed space a homeomorphism. Both are the coinduced topology.
  `IsKPCharacterLift.change_split` then transports the lifting relation
  between splitting data inducing the same topology. After unfolding the
  relation, congruence uses only equality of the topologies and proof
  irrelevance for the accompanying properties.
* `IsKPL2RightTranslationIsotypic.of_precomp_equiv` precomposes each intertwiner
  with the linear equivalence of the local representations. The
  intertwining equation follows from equivariance of the equivalence.
  Surjectivity preserves nonvanishing and puts every old image inside
  the corresponding new image. Monotonicity of closure gives the required
  inclusion for the closed span.

The arguments work in any rank and use the definitions of
`IsKPFinitePlaceLocalLift` and `IsKPL2RightTranslationIsotypic` as their
motivation.
