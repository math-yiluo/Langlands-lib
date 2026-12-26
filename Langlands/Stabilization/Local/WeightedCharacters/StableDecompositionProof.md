# Proof of independence for the stable recursion

`stableDecomposition_independent` proves `StableDecompositionStatement` by
comparing the two products of stable coefficients attached to a triple. The
argument uses the projection and compatibility conditions of `UnramifiedSystem`.

Throughout, $Z$ is the ambient commutative group, $T\le Z$ the subgroup containing
the translate $y$, $A_L\le T$ the connected centre `S.A L` and $D_L\le Z$ the full
centre `S.centreAt y L` at the class of $y$, for each Levi index $L$. The
hypothesis on $y$ says that its class lies in the support at every index.

## Centres

The class of $y$ projects to the classes of the same element in both factors.
Hence each intermediate pair occurs. For $(P,K)$ at $L$, `pair_centres` gives
$D_L\le D_P\cap D_K$ and $D_PD_K=Z$. Indeed the connected subgroups $A_P,A_K$
lie in the respective full centres and generate $T$. Since $D_PT=Z$, the
full centres generate $Z$.

Suppose now that $(I,J)$ contributes at $P$, and put $B=D_I\cap D_J$. Then
$D_P\le B$. The subgroup identity $D_P(B\cap D_K)=B\cap(D_PD_K)=B$ gives

$$
 [B\cap D_K:D_P\cap D_K]=[B\cap D_K:D_P\cap (B\cap D_K)]=[B:D_P].
$$

`triple_index` uses invariance of relative index under adjoining the subgroup
and multiplicativity in the tower $D_L\le D_P\cap D_K\le B\cap D_K$.
`centreAt_triple` applies this argument to the chosen data. It requires no
cancellation of a possibly zero index.

## Stable coefficients and values

`stableFactorAt_eq` unfolds the coefficient on a contributing pair. Swapping
the factors preserves both the Euclidean volume and the centre intersection.
For associativity, `regroup` matches the two ways of forming an ordered triple.
In `stableFactorAt_assoc` the preceding index identity reduces both denominator
products to the index in the same triple intersection. `measureFactor_assoc`
identifies the two products of volumes in the numerators. Multiplying by the
three function values and summing along this bijection proves associativity.

Finally `stableStep_at` evaluates the recursion at the chosen class and removes
the support tests using occurrence of both projected classes. The resulting
product is exactly `stableProductAt`. `WeightTree.eval_perm` now gives equality
of the functions on Levi indices for any permutation of the leaves and any
bracketing. Evaluation at the specified index proves the last assertion.
