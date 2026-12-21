# Localized orbit sections in induction–Jacquet terms

The terms $i_P r_P X$ of the complex used in AGIKMS, Appendix B, §§B.1–2,
are spaces of smooth induced functions. For a clopen region $C$ of the
compact quotient $P\backslash G$ and a vector $x$ of $X$, `orbitSection`
is the function

$$g\longmapsto \mathbf 1_C(Pg)[g x]_{U}.$$

The orbit function before restriction is the first adjoint of the identity
on the normalized Jacquet module. The two twists cancel. The cutoff uses
`smoothQuotientCutoff` with the compact open set $C$.

`localizeSection_induction` is a general fact about smooth induction from
a subgroup with compact coset space. Suppose a family of sections takes
every possible value at each point. Given a smooth section $f$, the sets
of agreement with the members of the family are clopen in the quotient by
local constancy and covariance. Choose a finite subcover. Successively
intersect a region with a member of this cover and subtract the intersection
from the region. This writes $f$ as a finite sum of sections of the family
cut down to clopen sets. For `orbitSection_induction`, surjectivity of the
coinvariant projection and invertibility of the group action give the
required surjectivity of evaluation.

`orbitSection_natural` identifies the action of an intertwiner on this
generating family. In the removed-root indexing of the complex, a transition
for $s\subseteq t$ carries the section for $(C,x)$ to that for the preimage
of $C$ in $P_t\backslash G$ and the same $x$. `Complex.transition_orbitSection`
proves this by the pointwise quotient formula for the transition. These
identities allow testing linear relations on the terms and their transitions
using the same underlying vectors.
