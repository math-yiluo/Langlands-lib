# The connected stabilization at a fixed radius

Arthur, *The Endoscopic Classification of Representations*, §3.2,
pp. 134–135, writes (3.2.3) as
\[
 I_{\mathrm{disc},t}(f)
 = \sum_{G'}\iota(G,G')\,\widehat S'_{\mathrm{disc},t}(f').
\]
`HeckeConnectedStatement` gives this identity in the component presentation
of `HeckeDiagram` at every \(t\geq 0\). Its component trace is the
ordinary distribution on the zero extension of the height restriction.
The recursive forms are the component restrictions of the ordinary
diagram's residuals at quasisplit sites.

## The principal class

`elliptic` partitions the actual global elliptic classes into the
quasisplit self class and the proper classes. The first part is empty at
a nonquasisplit site. `Principal` uses the endoscopic inputs of relevance
and coefficient one in the self case. Matching there is equality of stable
orbital evaluations, with the corresponding unramified lift and level
properties. `system` adds this class to the active proper set exactly at
quasisplit sites. All weights are `Setting.iota`.

## Scope and consequences

The hypotheses are `HeckeProperStatement`, the trace formula,
stabilization and transfer inputs of `HeckeDiagram.Inputs`, the principal
data just described and, in the nonquasisplit case, ordinary comparison
above a finite set at each radius. The central datum has the component
presentation of `HeckeComponent`. These hypotheses do not include an
identity of endoscopic characters for the representations being classified.

`Principal.Identity.sum` gives the full elliptic sum on every Hecke test.
`transfer` identifies the value of each summand before weighting on any
matching representative. `support` makes the finite set depend only on
the level and `finite` gives the equality there. Finally
`HeckeSystem.Stabilizes` combines the level expansions of the trace,
admissible transfer, this equality and the recursive stable reductions
needed for the comparison in §3.3.
