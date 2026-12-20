# Splitting the geometric fibre by vanishing in degree one

`Langlands.Geometry.Perverse.geometricSplitting` proves
`GeometricSplittingStatement`. Assume that ${}^pH^i(K)$ is arithmetically
pure of weight $w+i$ for every $i$. Write $P$ for pullback to the
geometric fibre and $L=PK$.

First `GradedPure.truncations` uses `arithmeticWeights` to shift these
objects by $-i$, obtaining purity of weight $w$. This property is stable
under extensions by `arithmeticExtensions`. Applying `perverseExtensions`
gives purity for $K$ and every upper and lower truncation.

For fixed $i$, put $A=t^{\le 0}(K[i])$, where $t$ is the middle
perverse structure. The truncation triangle gives a map

$$
{}^p H^i(K)\longrightarrow (t^{\le -1} A)[1].
$$

The unshifted target $t^{\le -1} A$ is isomorphic to
$(t^{\le i-1}K)[i]$ by the shift comparison and the absorption of
successive upper truncations. It therefore has weight $w+i$.
Thus the source satisfies the upper bound $w+i$ and the unshifted
target satisfies the lower bound $w+i$. With the extra shift by $1$,
`step_zero` applies `arithmeticVanishing` using $w+i<w+i+1$. The
connecting map pulls back to zero.

To pass to the geometric truncation triangle, `transferStep` uses
the equivalence between vanishing of the third arrow of a distinguished
triangle and the second arrow being an epimorphism. The image
triangle is distinguished because $P$ is triangulated. Its third
arrow is the zero pullback just computed followed by the shift
comparison, so its second arrow $PA\to P(t^{\ge 0}A)$ is epic.

Write $s$ for the geometric middle perverse structure. The lower
comparison from `geometricTruncation` identifies this epimorphism
with the projection $PA\to s^{\ge 0}(PA)$. Thus the connecting map
of the geometric truncation triangle for $PA$ is zero. Naturality
transports the vanishing along the isomorphism
$PA\simeq s^{\le 0}(L[i])$ obtained from the upper comparison and
the shift isomorphism of $P$.

This proves `VanishingSteps` for the geometric complex. Finally
`geometricBounds` transports the specified bounds to that complex
and `perverseSplitting` gives an isomorphism

$$
L\simeq\bigoplus_{i\in[a,b]\cap\mathbf Z} {}^p H^i(L)[-i]
$$

for any such lower and upper bounds $a,b$. The splitting is geometric.
The argument uses graded purity as a hypothesis throughout.
