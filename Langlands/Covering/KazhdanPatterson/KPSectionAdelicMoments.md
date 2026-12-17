# Adelic spectral moments with one varying local section

In `Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly` let an adelic
group receive the product of an archimedean and a finite group by a proper
continuous surjective homomorphism. Consider a continuous isometric action
on a Hilbert space. Assume a scaled power family at infinity for which the
first positive power at each compact open finite level acts by a trace-class
operator.

* `sectionOperators` treats a continuous compactly supported test for every
  odd power and every Schwartz–Bruhat function at a distinguished place.
  Assume that each test pulls back to that power times a finite Hecke
  function fixed on the right by a compact open subgroup. Applying
  `integral_traceClass` at this subgroup proves that the integrated action,
  multiplied by a fixed scalar, is trace class. The subgroup may depend on
  both inputs.
* `sectionMoments` assumes these integrated operators exist, the local
  insertion is a section extension, and the space is a Hilbert sum of
  invariant subspaces with separating irreducible admissible local models.
  For the selected family assume finite factors of compact support with one
  common right level, the product identities, and realization of the traces
  on the given quotient. Then the quotient traces satisfy
  `HasOperatorMoments` for a family of local character functions.
  Indeed `section_summand_traces` produces the factors in the trace of each
  compression. `operatorMoments` uses these factors with the common level.

* `HasSectionProducts` combines the product hypotheses with a compact
  support and right level condition for each individual finite factor, and
  a common right level for the selected family. In
  `sectionMoments_of_products`, the individual levels turn the factors
  into Hecke algebra elements for `sectionOperators`. The shared level
  then allows `sectionMoments` to apply.

These are internal consequences of the level and section trace formulas.
The common level condition only concerns the selected tests. In particular,
the auxiliary local corner idempotents need no simultaneous choice of level.
