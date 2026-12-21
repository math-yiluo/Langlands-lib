# Multiple groups, frames and the K-condition

The sources are James Arthur, *On the transfer of distributions: weighted
orbital integrals*, §1, pp. 7–9 (`arthur-1999-transfer-distributions-weighted-orbital-integrals`),
and *A stable trace formula I. General expansions*, §4, pp. 51–53
(`arthur-stable-trace-formula-I`). Work over a field \(F\) of characteristic zero.

`Component` gives a connected reductive \(F\)-group scheme \(G_i\), the
inclusion of its derived group and the simply connected cover of that
derived group. Write \(p_i:G_{i,\mathrm{sc}}\to G_i\) for their composite
in the direction of the covering map. `Component.project` applies it on
points. `MultipleGroup` describes the disjoint union by its finite nonempty
index set and these components, with the frame class below.
`MultipleGroup.points` keeps the index on each rational point. The group
law is on the points of an individual component.

## Frames

Let \(U=\operatorname{Spec}\overline F\) and
\(\Gamma=\operatorname{Gal}(\overline F/F)\), with the Krull topology.
`Frame` uses `LocalGroupIso` for \(\psi_{ij}:G_j\to G_i\) over \(U\).
These are natural group isomorphisms on all test schemes over \(U\).
The corresponding isomorphisms of simply connected covers are supplied
with their commuting squares against \(p_j,p_i\). The functions
\(u_{ij}:\Gamma\to G_{i,\mathrm{sc}}(\overline F)\) are locally constant.
The three conditions are
\[
\psi_{ij}=\operatorname{Int}(p_i u_{ij}(\sigma))\,\sigma(\psi_{ij}),\qquad
\psi_{ik}=\psi_{ij}\psi_{jk},\qquad
u_{ik}(\sigma)=\psi_{ij,\mathrm{sc}}(u_{jk}(\sigma))u_{ij}(\sigma).
\]
At a test point with structure map \(a:T\to U\), the translated
isomorphism uses \(\operatorname{Spec}(\sigma)\circ a\) with the same
underlying \(F\)-point of \(G_j\) over \(T\). On geometric points the
left action of \(\sigma\) is precomposition by `galArrow σ`.

`Frame.Equivalent` changes each \(\psi_{ij}\) by left composition with
\(\operatorname{Int}(p_i g_{ij})\) and replaces \(u_{ij}(\sigma)\) by
\(g_{ij}u_{ij}(\sigma)\sigma(g_{ij})^{-1}\), for geometric points
\(g_{ij}\) of the simply connected covers. `Frame.IsClass` specifies the
entire set of frames equivalent to a representative. `Frame.restrict`
keeps just the pairs indexed by a subfamily. `QuasiSplitTwist` adjoins
one quasi-split component and a frame class on this enlarged family with
a representative restricting to an original frame. This retains the
cochains from each component to the quasi-split group. Separately,
`MultipleGroup.IsQuasiSplit` asks for a quasi-split component in the
original family.

## Component condition

`KFamily` requires `MultipleGroup.IsK` for every frame. Each \(u_{ij}\)
must satisfy the crossed homomorphism law
\(c(\sigma\tau)=c(\sigma)\sigma(c(\tau))\).
For fixed \(i\), every locally constant crossed homomorphism \(c\) into
\(G_{i,\mathrm{sc}}(\overline F)\) must have a unique index \(j\) with
\[
p_i u_{ij}(\sigma)=g\,p_i c(\sigma)\,\sigma(g)^{-1}
\quad(\sigma\in\Gamma)
\]
for some **single** \(g\in G_i(\overline F)\). This spells out bijectivity
onto the image of \(H^1(F,G_{i,\mathrm{sc}})\to H^1(F,G_i)\).
The witness \(g\) need not lift to the simply connected cover.

Over a local field `LocalKGroup` is this family. Over a number field
Arthur also specifies a local product structure. The definitions here
cover the component condition before that further structure is given.
