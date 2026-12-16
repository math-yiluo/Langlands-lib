# Central support at interleaved strings

Write $n=2r$ and let $\lambda$ be the interleaving of two ascending strings with initial entries $u$ and $v$. Thus $\lambda_{2j}=u+j$ and $\lambda_{2j+1}=v+j$ for $0\le j<r$. Assume $\operatorname{Re}v<\operatorname{Re}u$. Let $W$ be a representation of the complexified real Lie algebra of $\mathrm{GL}_n(\mathbb R)$ with a nonzero upper triangular eigenfunctional of diagonal weight $\lambda+\rho$, where $\rho_i=(n-1)/2-i$.

`HighestStep.realSegmentWedgeSupport` considers the tensor product with the dual of the $r$th exterior power, twisted infinitesimally by $c$ times the trace. More generally $Y$ can be any representation mapping onto that product by a linear map intertwining every matrix unit. For any involutive pairing, take the normalized character of the interleaved strings starting at $u-1+c$ and $v+c$. Every central element taking the value one at that character acts nontrivially on $Y$. This is the central nonvanishing condition used for fusion in `RealSegmentFusionProjection`. The existence of the initial functional and of the intertwining surjection is assumed.

The proof uses ordinary matrix coordinates for the complexification. Select the even positions in decreasing order. For $i<k=2j$, the corrected gap from `RealSegmentHighestWedge` at weight $-\lambda-\rho$ is

$$
\lambda_k-\lambda_i-1+\mathbf 1_{2\mid i}.
$$

If $i=2l$ it equals $j-l$. If $i=2l+1$ its real part equals $j-l-1+\operatorname{Re}(u-v)$. Both are positive. `realSegmentWedgeFunctional` now produces the functional for the indicated shift. Pullback through the surjection preserves nonvanishing.

For any normalized eigenfunctional `NormalizedFunctional.support` computes the action of the center on its values by `VermaShifted.character_apply_functional`. The isomorphism `realOrdinaryLieMatrix` transports the enveloping action to ordinary matrices and `realPairedCharacterCoordinates` identifies the resulting scalar with the paired normalized character. A vector on which the functional is nonzero detects every central operator of value one. The argument does not assume a scalar central action on the whole tensor product.
