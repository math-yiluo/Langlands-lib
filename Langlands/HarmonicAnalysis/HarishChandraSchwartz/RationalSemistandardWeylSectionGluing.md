# Gluing pointwise Weyl comparisons on coherent orbit sections

Waldspurger's orbit sections in VI.1 of *La formule de Plancherel pour les groupes p-adiques* (printed pp. 295–296) use compatibility with the equivalences of inducing representations. The pointwise comparison is applied at each representative and reindexed by the bijection given by Levi conjugation. The inverse uses the inverse fiber comparison. To check coherence, every target inducing equivalence lifts to the source with the same linear equivalence, since inverse Levi conjugation is surjective on points. Inducing naturality transports coherence forward. It also reflects coherence by injectivity of each fiber map.

For a coherent section, `orbitCompactRestriction` pulls back to the unitary parameter representatives and reads the values in the fixed compact picture. If membership in the finite smooth families of that picture is preserved and reflected, then the ambient equivalence maps the smooth submodule onto the target smooth submodule. The restricted equivalence realizes the original pointwise maps by evaluation at each conjugate representative.

`parameterFiberCompactEquiv` is restriction to the compact subgroup at an
individual parameter. `orbitCompactRestriction_apply` expresses compact
restriction as evaluation in this chart. `orbitCompactRestriction_apply_of_equiv`
uses coherence to express the same restriction through another inducing
representative and its coefficient transport.
