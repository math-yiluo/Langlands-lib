# Reduction to rigidity of the discrete support

`Support.HasRigidSupports` asks that for each embedding of the ordinary representation of a tempered pair into normalized induction of a discrete series, the inducing data satisfy `Support.Rigid`. This includes existence of twisted transport and a restriction on central cocharacters fixed by all the symmetries.

`primitiveFiniteness_of_rigidity` reduces `Generation.PrimitiveFiniteness` to two hypotheses. One is `NormalizedExponentAnalyticTemperedStatement`, the comparison of analytic temperedness on irreducible subquotients with the normalized exponent condition. The other is `HasRigidSupports` for primitive pairs in the presence of `AdmissibleCharacter`. The reduction is internal to these formulations and `PrimitiveLevel`.

## Choosing a finite family

Fix the source, the lattice coordinates and the compact open subgroup. Index the family by the visible primitive pairs, which are irreducible by definition. For each pair the analytic comparison applies by admissibility, finite length, unitarizability and temperedness. Now `temperedIrreducibleDiscreteSeries` supplies a discrete-series embedding, and `discreteSeriesEmbeddingStandardReduction` places the parabolic and Levi in a fixed standard family. The proof packages these witnesses in `ParabolicDatum` while retaining the embedding and the square-integrability hypothesis for every Haar measure. The possible indices are subsets of a finite set of simple relative roots.

## Identifying presentations

For each attained index, fix one presentation of the parabolic and Levi. Equal subgroup functors give equal point images. The parabolic presentations are isomorphic over the ambient group, and uniqueness of the geometric unipotent radical therefore gives equality of the images of the radicals as well. The two identifications of the Levi point group with its image give a continuous group isomorphism between the Levi point groups. `Discrete.pullback` transports irreducibility and square integrability along it, using the pushforward Haar measure on the central quotient. On the common image the inducing actions agree, so congruence of normalized induction identifies the induced representations and preserves the given embedding.

Apply the rigidity hypothesis to these new presentations. `finite_parabolic` bounds the range of `twistClass` in each fiber, and `finite_by_fibers` gives the required finiteness on the entire family.
