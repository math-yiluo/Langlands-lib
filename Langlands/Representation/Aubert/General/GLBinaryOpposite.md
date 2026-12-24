# Opposite induction in two-block matrix coordinates

Let $F$ be a $p$-adic field with topological data $D$, and let $a,b>0$.
For $G=\mathrm{GL}_{a+b}$ with its diagonal torus and upper chamber,
let $K$ be the face `binaryRoots` and $\zeta$ any standard cocharacter
for this face. Write $L$ for `binaryLeviBlocks`, the chart of the rational
Levi in the block Levi of `twoBlocks a b ha hb`, and $\theta$ for the
ambient rational point chart `rationalPointsContinuousMulEquiv`.

`binaryOppositeEquiv` identifies the canonical normalized opposite induction
of a smooth complex Levi representation $\sigma$ with the pullback along
$\theta$ of the matrix normalized opposite induction of
$\sigma\circ L^{-1}$.

More generally, suppose $f\colon\sigma\to\tau$ is a surjective linear map
satisfying $f(\sigma(m)x)=\tau(L(m))f(x)$ for every $m,x$.
`binaryOpposite_surjective` gives a surjective intertwiner from the same
canonical induction to the pullback along $\theta$ of the matrix normalized
opposite induction of $\tau$. The carriers of $\sigma$ and $\tau$ may lie
in different universes.

Both results are specializations of the transport results in
`GLOppositeTransport`. The semidirect decomposition and closed unipotent
radical are those defining `canonicalOppositeInductionFunctor`.
`opposite_mem` identifies the opposite parabolic and radical with the lower
block subgroups, while `binaryLeviBlocks_embedding` makes the Levi embedding
compatible with $\theta$. These give the hypotheses of `lowerInductionEquiv`
and `lowerInduction_surjective`, respectively applied to the equivalence and
the surjection above.
