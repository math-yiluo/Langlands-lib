# Proof of the sum over rational classes

`Langlands.Ngo.Counting.orbitalMass` proves [`OrbitalMassStatement`](OrbitalMass.md). It implements the summation on p. 146 in the proof of Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Proposition 8.2.5, pp. 144–146. The hypotheses supply the rational class partition, orbital models and agreement of weights.

Suppose \(h\) takes the twist of an object \(x\) to \(p\) by Frobenius conjugation. Given an isomorphism \(x\simeq y\), let \(a\) label its inverse. Then \(ha\) takes the twist of \(y\) to \(p\). This proves that each part is closed under isomorphism.

For each rational class \(c\), unpack `IsOrbitalModel` and apply [`fixedMass`](FixedMassProof.md) with the quotient measure of the given `OrbitalFamily`. The volume of the kernel equals \(V\) by hypothesis. This gives finiteness of the full subcategory and computes its cardinality for every invariant character \(\chi\). Writing \(I_c\) for `classIntegral` at the unit test, the contribution is \(\chi(p_c)(V I_c)\).

Apply [`GroupoidCardinality.partition`](../../CategoryTheory/GroupoidPartitionProof.md) to these full subcategories. It gives finiteness of the whole twisted groupoid and splits the weighted cardinality into the class contributions. For the transporter \(g_c\) supplied by the family, substitute the assumed equality \(w(\operatorname{inv}(g_c))=\chi(p_c)\). Thus the mass is
\[
  \sum_c \chi(p_c)(V I_c)
    = V\sum_c w(\operatorname{inv}(g_c)) I_c.
\]
The sum on the right is [`kappaOrbitalIntegral`](../../Endoscopy/StableOrbit/Orbital.md) for the unit test. The argument uses no division by \(V\).
