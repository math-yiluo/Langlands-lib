# Local reference data from rational sections

In the proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), the same rational pair is used at every place. This module constructs the points and centralizer data in `LocalReference` by base change.

For $x\in G(F)$, `sectionAtPlace x v` is the $F_v$-point obtained by extending the section. This map is natural in $G$. The image of $x$ over $\overline{F_v}$ is also obtained by applying the chosen embedding $\overline F\to\overline{F_v}$ to `sectionPoint`. Indeed, on each side the map on the source scheme of the section is the unique map to the final object. `rationalAtPlace_sectionPoint` identifies the two paths using the coefficient equivalence for base change.

If the geometric centralizer of $x$ over $\overline F$ lies in a closed commutative subgroup $T$, `sectionAtPlace_centralizer` identifies the centralizer over $\overline{F_v}$ with the points of the completed subgroup. Apply `centralizer_le_of_sectionPoint` and commutativity to obtain equality of the subgroup functors. Both the centralizer of a section and the range of a subgroup commute with base change. Evaluating the resulting equality gives the assertion.

Given a `TorusMatch`, take $t$ in the rational points of its endoscopic torus and $x$ in the rational points of the inner form. `originalSection` maps $t$ into the original group by the inverse torus isomorphism and inclusion. With the centralizer bound for this section, `TorusMatch.referenceAtPlace` constructs the local reference data. Its original and endoscopic points are precisely the completions of the corresponding rational images of $t$. Stable conjugacy to $x$ enters separately in `CoverDiagram.referenceLift_nonempty`.
