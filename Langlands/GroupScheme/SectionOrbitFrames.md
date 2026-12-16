# Frames over the orbit of a section

`SectionOrbitFramesStatement` is the local calculation underlying
neutrality in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.2, printed p. 31, Proposition 2.2.1. It uses a general action and a
section in place of the adjoint action and the Kostant section.

Let $G$ act on $Z$ over $S$ with $Z$ separated over $S$. Fix an invariant
map $\chi:Z\to C$ and a section $\epsilon$. Assume the section orbit
$(g,c)\mapsto g\epsilon(c)$ factors through $i:R\to Z$ by a smooth
surjection $p:G\times_S C\to R$. In the regular case $i$ is the open
immersion of the regular locus.

On a test $c:T\to C$, `IsOrbitObject` asks that a map $\varphi:P\to R$
from a left fppf $G_T$-torsor satisfy two conditions. The composite
$i\varphi$ has invariant $c$ and is equivariant on all tests over $T$.
`IsSectionFrame` means that $i\varphi$ sends the chosen torsor point
to the section at the specified parameter.

The conclusion gives a flat, locally finitely presented, surjective
scheme over $T$ with a frame. On every test over $T$, the pullback
of $J=\epsilon^*I$ preserves frames and acts simply transitively on
them. The action uses `sectionGroupInclusion`, obtained by identifying
$c^*J$ with the stabilizer at $\epsilon c$. The statement concerns the
local sections and their changes of frame. It does not assert an
equivalence of stacks.
