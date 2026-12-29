# A normal integral component over a coordinate disc

Let $p:Z\to X$ be a finite map of smooth curves over a field $k$, with
$X$ proper. For a coordinate disc $d$ at $v$, set $O=k[[t]]$ and
$P=\operatorname{Spec}O\times_X Z$. The two lemmas in
`NeutralKernel.Support.Disc` give the geometric part of `DiscBranchStatement`.

`normal_cover` proves that $P$ is normal. Properness and smoothness give a
Noetherian base $X$ of dimension at most one. The smooth curve $Z$ is regular
and hence normal, so its identity is a curve normalization, with the whole
curve as the dense open. To apply `FormalDisc.completion_of_projected_disc`,
the proof uses the identity on $k$ and the inverse of the projection
$\operatorname{Spec}k\times_{\operatorname{Spec}k}X\to X$. The closed
immersion of the length-two truncation then identifies $O$ with the
completion of the local ring at $v$, compatibly with the disc map.
`Defect.normalization_completed` makes the identity of $P$ a curve
normalization as well. Its source is therefore normal.

`normal_part` also assumes $p$ flat. Given $y\in Z$ over $v$, the equality
`d.closed` lets us lift the closed point of the disc and $y$ to a common
point $x$ of $P$. Finiteness over the disc makes $P$ Noetherian. The open
subscheme `ComponentDeck.part x` on the connected component of $x$ is also
closed by `ComponentDeck.closed`. It inherits normality, and
`connectedLocallyNoetherianDomainStalksIntegral` gives integrality from
connectedness and the domain stalks. The first projection is finite flat by
base change. Restricting it to the component preserves finiteness by the
closed immersion and flatness by the open immersion. The lemma retains a
point of the component over both $y$ and the closed point of the disc.
