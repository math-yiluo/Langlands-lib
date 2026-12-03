# Multiplicity one in the Jacquet module on the inducing covered Levi

Let \(\rho\) be an irreducible cuspidal smooth representation of the
covered standard Levi \(M_I\) inside \(M_K\). Assume the cuspidal
geometric lemma `KPLeviCuspidalGeometricLemmaStatement` and assume
that a permutation lift normalizing \(M_I\) and preserving the
isomorphism class of \(\rho\) belongs to \(M_I\).
Then \(\rho\) occurs with Jordan–Hölder multiplicity one in
the normalized Jacquet module \(r_I^K i_I^K \rho\).

Use the geometric lemma with the same Levi at source and target.
A proper subset of the target root set has strictly smaller
cardinality than the source root set, so every grade outside the
full grades is zero. `zeroFactorDeletionTheorem` deletes them
and retains one grade for each full index. Conjugation transport
is by a group equivalence, so the resulting grades are irreducible.

A remaining grade is isomorphic to \(\rho\) precisely when its
conjugating lift belongs to \(M_I\). The forward implication uses
the hypothesis on the lifts, and the reverse implication uses the
inner-conjugation isomorphism. The identity lift is represented
in the filtration and the comparison of full indices modulo
\(M_I\) makes that index unique. Counting it gives the displayed
multiplicity in the actual composition series after deletion.

This is the same-Levi consequence of the cuspidal geometric
lemma used in Kaplan, Lapid and Zou, Proposition 5.7 and Lemma 5.8.
