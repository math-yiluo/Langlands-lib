# Arithmetic Frobenius above the quotient chart

Let $C$ be the quotient chart, $A$ the cover chart and $N$ the integral
closure of $A$ in the finite Galois lift. For a maximal ideal $q$ of $N$,
`baseCard` is the cardinality $c$ of the residue field at its image on
$C$, computed by contracting through $A$. `IsChartFrob q c g` means that
$g$ stabilizes $q$ and sends each $z$ to $z^c$ modulo $q$.
`FiniteLift.chartFrob` chooses such a lift in the full decomposition group.
Any two such lifts differ by inertia, and multiplication on the left by
inertia preserves the property. Both claims follow by subtracting congruences.

Existence follows from Mathlib's `IsArithFrobAt.exists_of_isInvariant`.
The normalization is finite over $A$ by separability and the Dedekind
domain hypothesis, hence finite over $C$. The full action is compatible
with the action on its fraction field by `DiagonalNormalizationAction`.
As $C$ is integrally closed, `IsGaloisGroup.of_isFractionRing` identifies
the invariants with $C$. The residue upstairs is finite by module finiteness
over the residue of the cover. These give the hypotheses of the existence
theorem with the composite algebra map from $C$.

`deckProj_frob` restricts the congruence to $A$ and uses uniqueness of
`deckFrob` there. `reduction_frob` applies it to the integral vector, using
Galois equivariance. Thus for any Frobenius lift $g$ and character $\chi$,
with $d$ the degree on the quotient from `DiagonalClosedDegree`, the reduced
vector $Z$ satisfies
$$Z(w(g)\chi)=Z(\chi)^{|k|^d}.$$
