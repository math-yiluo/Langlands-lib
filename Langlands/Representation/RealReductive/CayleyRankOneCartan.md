# The Cartan for one inverse Cayley transform

For a parabolic pair $Q$, `RankOneCayleyChart` consists of a $\theta$-stable
Cartan $\mathfrak h$ whose entire split part $\mathfrak h\cap\mathfrak p$
equals that of $Q$ under the ambient inclusion, a real root $\alpha$ on
$\mathfrak h$, and a real root triple for $\alpha$ with compact inverse
Cayley Cartan. These are the geometric inputs to the single-pair test in
`CayleyWallSingularityTest`.

`nonempty_rankOneCayleyChart_iff` proves that this data exists exactly when
$Q$ is cuspidal, its split part has dimension one, and the ambient group has
a compact Cartan. The dimension counts the entire split part, including any
split center. No connectedness assumption is needed.

## Construction and converse

`zeroLevi_hasCompactCartan_of_isCuspidal` carries the compact Cartan of the
zero Levi Lie algebra through `zeroLeviLieAlgebraEquiv`. For any cuspidal
pair, `exists_thetaStableCartan_splitPart` then applies `exists_cartan_sum`
to adjoin the split part of $Q$ to this compact Cartan. In these sum
coordinates the Cartan involution takes $(a,t)$ to $(-a,t)$. An element
in $\mathfrak p$ has $t=0$ by disjointness of $\mathfrak k$ and
$\mathfrak p$, which identifies the split part.

A $\theta$-stable Cartan is compact exactly when its intersection with
$\mathfrak p$ is zero. This follows by disjointness in one direction and
`exists_cartan_compact_add_split` in the other. With one split dimension
the Cartan constructed above is therefore noncompact. The ambient compact
Cartan allows `exists_realCartanRoot_of_not_compact` to produce a real root.
Choose a triple by `nonempty_realCartanRootTriple`. The inverse Cayley
Cartan is $\theta$-stable and `finrank_inverseCayleyCartan_splitPart`
reduces the split dimension by one, so the result is compact.

Conversely, start from a chart. The compact inverse Cartan witnesses the
ambient existence condition. The same dimension formula gives exactly one
split dimension on the original Cartan. Its attachment to $Q$ supplies a
compact zero Levi Cartan by `zeroLeviCartan_isCompactCartan`, giving
cuspidality by `isCuspidal_of_hasCompactCartan`.
