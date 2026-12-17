# Detecting constant families by field endomorphisms

For a functor \(F\) on commutative \(K\)-algebras, `FixedOnClosedFields`
requires every \(K\)-endomorphism of every algebraically closed extension
\(L/K\) to act trivially on \(F(L)\). Endomorphisms need not be surjective.

This gives a test for the constancy needed in the local Picard dimension
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.8, pp. 48–49. The argument is general and imposes no finite type
hypothesis on the stages of the ind-scheme.

* `FixedOnClosedFields.purelyInseparable` considers a monic family over a
  field \(R/K\). Each \(K\)-embedding of \(R\) into an algebraic closure of
  \(R\) extends to a \(K\)-endomorphism of that closure. The images of the
  family under all these embeddings agree. Monicity implies that the
  embeddings coincide, so \(R/K\) is purely inseparable.
* For algebraically closed \(K\), apply this to the canonical morphism from
  the spectrum of the residue field of any point of a stage. It gives a
  monic family. The residue field is therefore algebraic over \(K\), and
  its structure map from \(K\) is an isomorphism.
* `FixedOnClosedFields.constantOnDomains` factors a geometric point through
  the residue field of its image in a stage and uses the inverse of this
  isomorphism to exhibit a \(K\)-point. The lemma
  `constantOnDomains_of_fields` then descends this equality along the
  embedding of an integral domain into an algebraic closure of its field
  of fractions.
