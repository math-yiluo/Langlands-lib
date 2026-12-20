# Specialization to the twisted hyperspecial Levi model

`pinnedDecomposition` proves `PinnedDecompositionStatement`.

Use the module topology and spectral valuative relation on $E$.
`LocalField.FiniteExtension.algebraMap_vle_iff` gives compatibility of the two
valuations. Each power of the pinned automorphism acts continuously by the
continuity of a morphism on rational points.

`finitePinnedChart` gives the two subgroup comparisons and the corrected
action. `chartTopology` gives a Hausdorff topological group and closed
embedding, and `twistedPower` gives both translations. Apply `pinnedJordan`
with these data. For the Levi restriction, the subgroup is closed because the
Levi inclusion is a closed immersion and induces a closed embedding of
rational points. The unit conclusion uses the other subgroup comparison.

Write a twisted point as $x\dot\delta$. On ordinary points its action is
conjugation by $x$ after the origin automorphism. Membership in the twisted
unit puts $x$ in the integral group. Conjugation by a section lifting $x$,
composed with the given integral automorphism, then induces the desired
algebraic action on the generic fibre.

For a prime-to-residue-characteristic point of the twisted Levi unit, write
$x=m(y)$. The level identity for the Levi puts $y$ in the integral Levi
subgroup. Apply `exists_smooth_fixed` to the composite action and use this
representative, the chosen coordinate and the given order relation to form a
`CentralizerPoint` with the required underlying twisted point.
