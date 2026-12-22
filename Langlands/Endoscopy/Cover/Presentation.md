# The cover from an admissible torus presentation

The source is T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, Lemma 2.3.2 and Construction 2.3.3 on pp. 21–22
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

## Input on rational points

`TorusPresentation U H G T` takes the exact sequence of Lemma 2.3.2 as
data. With the field suppressed in the notation, the application has
$U=T_{\rm sc}(F)$, $T=T(F)$, $H=G_{\rm sc}(F)\rtimes T(F)$ and
$G=G(F)$. Write $r:U\to H$ for the inclusion, $p:H\to G$ for the quotient,
$f:H\to T$ for `torus` and $j:T\to H$ for `sectionHom`. The hypotheses
include centrality of $r(U)$, as holds for the relation
$r(u)=(j_{\rm sc}(u),\bar u^{-1})$ because conjugation by $\bar u$ acts
on the first factor through $j_{\rm sc}(u)$ and the torus fixes its own
preimage. In particular `torusMap` sends $u$ to $f(r(u))^{-1}=\bar u$.
The first factor is represented by $\ker f$, and the element `scTorus u`
there is $r(u)j(\bar u)$.

The other inputs are an abelian extension $K\to A\xrightarrow{d}T$ with
compact kernel and a continuous lift $\sigma:U\to A$ of `torusMap`.
The intended lift is the splitting of Construction 2.3.1. The theorem
separates the quotient construction from the existence of this splitting
and the rational point sequence. We assume both input sequences are
topologically exact, $f,j$ are continuous, $A,H$ are locally compact
Hausdorff topological groups and $T$ is Hausdorff.

## Construction and conclusion

The pullback $A\times_T H$ is the lifted semidirect product. The subgroup
`relation` consists of $(\sigma(u)^{-1},r(u))$. Its centrality supplies
normality for `SplitQuotient`. `PresentationStatement` asserts that
`extension` on this quotient is a central topological extension of $G$
by $K$, with locally compact Hausdorff total group. The maps `scLift`
and `torusLift` induced by $h\mapsto(1,h)$ and $a\mapsto(a,j(d(a)))$
are continuous homomorphisms over the expected maps to $G$. The latter
preserves the kernel and on $\sigma(u)$ agrees with the former on
`scTorus u`. Thus the splitting over the simply connected group extends
the given lift of the simply connected torus.
