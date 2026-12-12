# Twisted elementary levels for regular torus elements

This module derives the level conditions for the twisted trace formula of Labesse, Duke Math. J. 61 (1990), Proposition 7′, pp. 526–527. The two existence theorems concern the full upper similitude group and each standard Levi obtained by scalar extension. They assume matrix root data and regularity both at the upper torus element $t$ and at its base norm. They produce an elementary level and an opposite subgroup, both preserved by the cyclic generator.

## Passing from ordinary to twisted conjugacy

Given an ordinary strict Iwahori filtration, `twistStrictFiltration` uses stability under the automorphism $\sigma$ of each level and the opposite radical. Its lower contraction applies the ordinary one to $\sigma^{-1}l$. The twisted saturation theorem for strict filtrations then identifies the elementary support with the double coset, since $t$ commutes with the Levi.

For the transporter, suppose $k^{-1}mt\sigma(k)=m't$ with $k$ in the ambient level and $m,m'$ in its intersection with the Levi. Taking the ordered norm over a period $d$ cancels the intermediate translates of $k$ and gives

$$ k^{-1}N(m)N(t)k=N(m')N(t). $$

Here the norm separates on these products by centrality of $t$ in the stable Levi. Both Levi norms still lie in its compact part. The ordinary transporter condition at $N(t)$ forces $k$ into the smaller level. This proves `twistedLevel_of_norm`, using the ordinary level at $t$ for the contraction and subgroup conditions.

## The matrix application

`action_mem_regularFiltration_iff` uses the stability results of `SimilitudeElementaryCoefficientLevels` at the diagonal reduction level and the positive principal levels. To apply the ordinary transporter theorem upstairs, `isRegularFor_norm` takes the strict valuation inequalities for the base norm to the upper coefficient factors. A ratio of valuation less than one has powers tending to zero. Continuity of the component field map preserves this limit, hence the strict inequality. Scalar extension also copies the blocks at the corresponding coefficient factors.

The embedded group argument `twistedLevel` pulls these properties back along the inclusion. For the full group the inclusion is the identity. For a standard Levi the relevant positive entries are those within each block, and the inclusion commutes with the cyclic action and the ordered norm.
