# Compact restrictions and flat transport on both components

We use the flat sections underlying the parameter-dependent operators in
AGIKMS (arXiv:2410.13504v3, §§1.2–1.3, §1.7 and Appendix A.6).
The construction extends `ArchimedeanFlat` to the two cosets of an open
subgroup. Each section is determined by its restrictions to $i(K)$ and
$\epsilon i(K)$, by compact determination on the subgroup in each chart.

`FlatAt` asks for the reflection extension criterion at a parameter and
preservation of $K$ under conjugation whenever the reflection equation is
imposed. It is automatic in the independent case. `Outer.flatAt` proves it
from the inducing involution, its Levi intertwining law and invariance of
the parameter. For two such parameters `flat` is a complex linear
equivalence. It applies `flatTransport` to both restrictions. To see that
the new pair obeys the target equation, form the reflection of one new
section and compare it with the other on $K$. They agree there by the
old equation, since both compact restrictions are unchanged. Reversing
the parameters gives the inverse, and successive transports compose.

`picture` transports a full intertwiner to fixed fibers at source and
target. For `lift`, each chart gives the corresponding `inPicture`.
Compatibility transfers in both directions by composition with the flat
maps. For `liftOuter`, the input comes from the opposite chart precomposed
by the reflection. This pullback commutes with parameter transport since
it agrees on the maximal compact subgroup and both outputs belong to the
same smooth induced space.
