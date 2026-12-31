# A centralizer chart for a lifted correction

Fix a local Lie family, a regular parameter $b$, a toral point $Z$ and a
`CoverCorrection` with lifted diagonalizer $g$. Write $\Omega$ for the
separable closure of the local field $F$ and $\pi$ for the projection of
the simply connected cover into the Levi.

`CoverCorrection.chart` assumes the Weyl unit centralizer statement for the
model pinning and that $Z$ represents $b$. It gives an `OrdinaryChart` at
the family base with diagonalizer $\pi(g)$. The proof uses the original
representative of the family for its Cartan vector and unit conditions.
Both diagonalizers give the same vector by `LocalLevi.diagonalizes_iff`.
The full centralizer result and toral conjugation therefore apply to the
prescribed diagonalizer. Torus duality supplies the class map.

Let `L` be a `CoverAlignment`, with field isomorphism
$\varphi:\Omega\simeq_F K$, point $m$ and index map $e$. For any chart,
`chartCoroot` sends a pinned cover index $i$ to the cocharacter of its
centralizer $T$ over $\Omega$ obtained from the datum coroot for the Levi
index of $e(i)$ by the chart coordinates. This definition is derived to
compare the geometric splitting factor with the model correction.

For a chart with the specified diagonalizer, `projected` identifies the
projection of the $i$-th pinned coroot evaluated at $t\in K^\times$ and
conjugated by $\varphi(g)^{-1}m$. It is the image under $\varphi$ of the
chart cocharacter evaluated at $\varphi^{-1}(t)$ and included in the Levi.
Indeed, the alignment identifies the conjugate by $m$ after projection.
Inverse chart conjugation and `OrdinaryChart.coroot` then identify the
conjugate by the full frame.

`mapped_atUnit` gives the field comparison independently for a tower
$F\subset K\subset E$ and an $F$-isomorphism $E\simeq K$ left inverse to
scalar extension. If a cocharacter over $E$ is the scalar extension of one
over $K$, the corresponding evaluation followed by a group morphism returns
the original value under this isomorphism. This follows by extending the
unit and its cocharacter together and composing the coefficient maps.
