# Co-tempered character relations on one measured atlas

This is an internal reduction for AGIKMS, Theorem 1.10.5(1) (p. 33) and the proof of Theorem 5.4.1 (pp. 102–103). It treats a positive-degree co-tempered key. All packet and transfer expressions refer to a fixed local system, with the equality `ha` identifying its point transfer with the atlas table.

## From measured rows to ordered inputs

`MeasuredRows.ReferenceNormalization` records the discriminant scale, a coordinate on the measured group row, two factor entries in the atlas, and the motions of the resulting reference. It is indexed by coverage of that very transfer choice. In `measured_diagram` coverage comes from one principal lookup, the entry lookups of the measured rows and the identity-component condition in the even orthogonal case.

`MeasuredRows.orderedInputs` obtains the mixed charts and product tests from the reference on those rows. Regularity turns the generated tests into the required grid. Measured Levi charts, restriction and class descent then give the test geometry. The ordered criteria and packet signs use the supplied presentations, ordinary catalog, inner kinds, relabeling and three induction models to obtain the ordered inputs.

## The common character calculation

`LocalSystem.measured_diagram` selects the GL comparison through `ParameterCharts.measured`. Its scalar detection and the geometry derived from its rational rays concern the same comparison. The ordinary induction for the principal argument comes from the ordered cuts at zero. The sign input supplies duality, the star identity and virtual compatibility. The proof obtains the principal and ordered Aubert relations on rows and transfers both to point measures. It also derives the prescribed pairing from assignment and carries multiplicity freedom from the original tempered packet to its swap.

Under either Hypothesis 5.1.1 or Hypothesis 1.10.4 the proof uses the two tempered character identities at the original key. The principal argument uses preservation of Haar measure and matching for the selected comparison. The ordered argument uses field exchange, the catalog choices and the original rows, deriving the ordinary twist from the ordinary catalog. Applying the two side identities in the given order yields the character relations for the co-tempered packet on rows and points. Multiplicity freedom follows under Hypothesis 5.1.1, or from the additional `Below` and `Early` data for the tempered packet. The proof does not use Hypothesis 4.4.2.

This result is conditional on the geometric operators and sign data, parameter and weight comparisons, cuts and rays, measured charts and reference normalizations, restriction and class descent, the catalog and twist conditions, and assignment at the ambient key and its chosen factors. It does not construct those inputs for every local system.
