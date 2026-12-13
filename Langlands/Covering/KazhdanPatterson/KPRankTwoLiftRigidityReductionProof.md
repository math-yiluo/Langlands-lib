# From equivalent linear lifts to a common genuine component

`kpRankTwoLiftRigidityReduction` proves the implication in
`KPRankTwoLiftRigidityReductionStatement`. It assumes the good regular
support criterion, local character integrability and the global
multiplicity-one assertion for shared genuine components.

Apply the last assertion with the original field, cover, measure,
coefficient character and subspaces. At every finite place where the
lifting hypothesis holds, take its two splitting witnesses. Their
topologies agree by `kpLocalTopology_eq` because the map from the
adelic factor is the same. Apply `IsKPCharacterLift.change_split` to
read the second relation in the first topology.

The completion has characteristic zero by injectivity of the algebra map.
Use its primitive roots and the inverse arithmetic Hilbert pairing, with
`WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect` supplying the
Steinberg defect relation. Then `rankTwo_equiv_of_characterLifts` gives
an equivalence of the two genuine representations using the first two
inputs. Retain the first representation and its irreducibility and
admissibility. Transport the isotypicity of the second subspace along
the equivalence by `IsKPL2RightTranslationIsotypic.of_precomp_equiv`. This gives
both isotypicity conditions for the same representation on the original
cofinite set. No global realization of the linear components is used.
