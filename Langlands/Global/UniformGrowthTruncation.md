# Truncation as a continuous linear map on a uniform-growth space

Fix a compact open level $L$, a growth exponent $R$, a positive-dimensional
matrix embedding, and a norm-one Lie atlas compatible with the chosen smooth
model. The theorem `exists_uniformGrowthTruncation` gives a real threshold
$c$ such that for every truncation parameter $T$ with $\alpha(T)>c$ for
each simple relative root there is a continuous complex-linear map
$$B_T:\mathfrak F_{R,L}\longrightarrow L^2(G(F)\backslash G(\mathbb A)^1).$$
Here $\mathfrak F_{R,L}$ denotes `UniformGrowthFrechetSpace`.
`RealizesUniformGrowthTruncation` requires that $B_T f$ be represented
almost everywhere by `normOneTruncation` applied to the restriction of
$f$. The measure is `normOneRationalQuotientHaarMeasure`.

## Proof and origin

This operator form follows from `exists_normOneTruncation_eLpNorm_le`.
The smoothness and rational invariance of an individual restriction follow
from `compactGrowthFamilyNormOne` on its singleton. The defining level
condition gives invariance under $L$ itself. Thus the estimate applies at
the same level to every vector. By
`exists_norm_normOneDifferential_le_weightedDerivative`, each derivative
bound in the estimate can be taken to be the norm of a continuous linear
image under `weightedDerivativeCLM`.

On representatives, subtraction follows from `normOneTruncation_sub`
and scalar multiplication from `normOneTruncation_restrict` and
`truncation_const_mul`. For a fixed $T$, apply the estimate to the singleton
parameter set. It yields membership in $L^2$ and bounds the norm by a
constant times a finite sum of the weighted derivative norms. The linear
map to equivalence classes is therefore continuous at zero and hence
everywhere. The finite set of derivatives and the constant may depend on
$T$.
