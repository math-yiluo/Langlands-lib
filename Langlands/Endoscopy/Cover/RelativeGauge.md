# Relative position over a system of gauges

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
Construction 3.3.1, pp. 53–54, compares the two torus embeddings at a common
gauge for the ambient roots, restricted for the subgroup roots. This result
spells out the passage from characters at individual gauges to a single
character on compatible tuples. It uses the bounded cochain model of §2.8,
p. 40. It allows any nonempty index type and a common positive degree $n$.

The inputs in `RelativeGaugeStatement` are finite torus covers with labels
$x_i$ representing cocycles $t_i$, the torus correspondence `TorusCoverAt`,
an injective dual torus map $j$, and two families $g_i,h_i$ of Weil pullback
maps with common target. In the four-cover application the labels are
$(r_G/r_H)/(x_H/x_G)$, and $h_i$ includes the composition with the subgroup
embedding. The input genuine character at each index must have a parameter
realizing `HasSectionRatio` for every pair of dual torus conjugators there.
These are the fixed-gauge data of `FourCoversStatement`.

`IsRelativeGaugeChange` requires that, after separate dual torus conjugations,
the new sections are the old ones multiplied on the left by $j(s_G)$ and
$j(s_H)$. Their ratio $s=s_G/s_H$ must have finite image and values killed
by $n$. Such changes are assumed to exist for each ordered pair of indices.
This is a conditional comparison of aligned maps. It does not construct the
maps or choose their conjugators from a root system.

For **every** such change from $i$ to $k$ the statement gives a bounded pair
with cochain $s$, negative differential $t_i/t_k$ and exponent dividing $n$,
whose evaluation realizes the same topological isomorphism of covers.
`IsCharacterLimit` specifies that the projection and the genuine character
determine this map uniquely, even among functions. The maps compose exactly
and give identities at equal indices. Every coordinate projection from the
limit is a topological isomorphism, and there is a unique continuous character
of the limit whose value is computed by the given character in any coordinate.
