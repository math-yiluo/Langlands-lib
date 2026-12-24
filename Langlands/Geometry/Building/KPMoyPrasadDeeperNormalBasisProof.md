# Deeper translated Moy–Prasad groups form a compact-open normal basis

`Langlands.Geometry.Building.moyPrasadDeeperNormalBasis` proves
[`MoyPrasadDeeperNormalBasisStatement`](KPMoyPrasadDeeperNormalBasis.md).
Fix an apartment point $x$, an element $g$ of $G(F)$ and a depth $r\ge 0$.
Write $P_{x,t}$ for `Zf.moyPrasad x t` and put $K_t=gP_{x,t}g^{-1}$.
The proof treats both ambient subgroups at once. For **every**
$0\le t\le r$, the groups $K_s$ for $s>r$ form a neighborhood basis of
$1$ in $G(F)$ and are compact, open and normal in $K_t$.
Taking $t=0$ gives the translated parahoric by `moyPrasad_zero`.
Taking $t=r$ gives the second assertion.

## Why the tail has trivial intersection

By `moyPrasad_antitone` and `Subgroup.map_mono`, the groups $K_t$ decrease
with depth. For each $t\ge 0$, the depth $s=\max(t,r+1)$ belongs to
`Set.Ioi r` and satisfies $K_s\subseteq K_t$. Hence

$$
\bigcap_{s>r} K_s \subseteq \bigcap_{t\ge 0} K_t
  = g\left(\bigcap_{t\ge 0} P_{x,t}\right)g^{-1} = \{1\}.
$$

Conjugation is injective, so `Subgroup.map_iInf` gives the first equality.
The second uses `iInf_moyPrasad_eq_bot` with the apartment axioms and the
commutator condition from `Zf.SatisfiesFiltrationAxioms`.

## Compactness, openness and normality

Connected reductivity supplies smoothness, so `rationalPoint_isTopologicalGroup`
applies to the rational-point topology. Conjugation is the composite of the
homeomorphisms of left multiplication by $g$ and right multiplication by
$g^{-1}$. Its image of $P_{x,t}$ is the underlying set of $K_t$. Thus
`isCompact_moyPrasad` gives compactness of $K_t$, and `isOpen_moyPrasad`
gives openness of every $K_s$ in $G(F)$. Both results use the supplied
open centralizer filtration.

For $t\le r<s$, antitonicity gives $K_s\le K_t$. Before conjugation,
`moyPrasad_le_parahoricAt` and `parahoricAt_le_normalizer_moyPrasad` give

$$P_{x,t}\le P_x\le N_{G(F)}(P_{x,s}).$$

The second inclusion uses the filtration axioms and the additional double-root
commutator condition. Mapping the inclusions by conjugation and applying
`Subgroup.le_normalizer_map` gives $K_t\le N_{G(F)}(K_s)$, hence normality.

Finally, [`compactOpenNormalBasis_of_antitone`](../../BruhatTits/SpecialCompact/MoyPrasadNormalBasis.md)
applies to the nonempty ordered set `Set.Ioi r`. Each $K_s$ is closed
because it is an open subgroup, hence compact inside $K_t$. Compactness
and the trivial intersection force some member of this decreasing family
inside every neighborhood of $1$.

This proves the neighborhood and normality assertions for the supplied
filtration. The [statement page](KPMoyPrasadDeeperNormalBasis.md) explains
their relation to Moy–Prasad, Theorem 2.2 and §3.2. Iwahori decomposition
is a separate assertion.
