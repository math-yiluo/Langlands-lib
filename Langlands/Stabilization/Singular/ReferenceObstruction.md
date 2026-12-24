# Changing the rational reference point

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.8,
p. 384, identifies the obstruction characters obtained from stably conjugate
rational reference elements. `ReferenceObstructionStatement` formulates the
identification for the two reference elements in a common inner form. The
assumptions include reductivity of both derived centralizers and the
component identifications of §6.5 (`IsComponentComparison`).

For a derived conjugator $p$ carrying the first reference element to the
second, conjugation restricts to an inner identification $\varphi$ of the
derived centralizers. Its contravariant map $D$ on fixed dual components
restricts via the two component identifications $e,f$ to a map $W$ from
the second obstruction group to the first. `Reference.IsComparison` in
`SemisimpleDatum` asks for such a realization of $W$. Uniqueness concerns
$W$ across all choices of $p$ and $\varphi$. The obstruction in the second
coordinates is the character $\chi\circ W$ when the first is $\chi$.

The explicit cohomological duality hypothesis `InnerAdelicDuality` is the
specialization of §§2.7–8, p. 377, to a diagonal twist lifted to a genuine
cocycle. It concerns arbitrary locally constant quotient cocycles for the
two groups. In the second coordinates the first action is twisted by $b$.
The two cocycles correspond to $c,a$ there, with $c_\sigma=a_\sigma b_\sigma^{-1}$
after the geometric identification and projection. Lemma 2.8 identifies
their evaluations by precomposition with $D$. This input involves neither
reference elements nor the projection to the obstruction group.
