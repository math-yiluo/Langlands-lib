# The twisted splitting invariant and its ordinary image

`RefinedSplittingStatement` constructs the unique diagonal splitting cocycle of a frame with a Galois-equivariant Tits section. It is locally constant and fixed by the twist. Changes of frame are coboundaries with fixed witnesses. In a model of the fixed torus, the resulting class is unique, is independent of the frame and maps to an ordinary splitting invariant.

## The cocycle

Fix a separable closure $K/F$, a [twisted pinning and a frame](SplittingPath.md) $X$ at $i:T\to G$ with invariant $a$-data, and [Galois equivariance of the section](SplittingComposition.md). `X.IsDiagonal z` requires the cocycle $z$ in $T(K)$ to take at each $\sigma$ the value of every path from $X$ to itself over $\sigma$. The [normalizer decomposition](SplittingDecomposition.md) ensures such a path exists and is unique. In the ambient group this is
$$
i(z_\sigma)=h_X x(\sigma_T)n(w_X(\sigma))\sigma(h_X)^{-1},
$$
with $x$ in pinned coordinates. The assertion `TransferFactor.IsSplittingCocycle` uses the same product transported to $T$.

For every other frame $Y$ for the same data the two diagonal cocycles satisfy
$$
z_{Y,\sigma}=t^{-1} z_{X,\sigma}\,\sigma(t)
$$
for a single $t\in T(K)^\theta$. This allows both the fixed conjugating element and the transported positive system to vary.

## The refined class

Use a [fixed torus model](FixedCocycle.md) $j:S\to T$, so that $j$ identifies $S(K)$ with the fixed points of $\theta$. `X.IsRefinement j c` says that $c\in H^1(F,S)$ has a locally constant cocycle representative lifting a diagonal cocycle for $X$. This singles out one class $\lambda(T,\theta)$ in the model. All the frames give this class, and $j_*\lambda(T,\theta)$ satisfies `TransferFactor.IsSplittingInvariant`.

## Origin and scope

This is the cocycle and frame independence assertion of Kottwitz–Shelstad Proposition 2.2.3 expressed for explicit data. In the semisimple simply connected setting of the paper the intended model is $T^\theta$. The statement takes a frame, equivariance of the section and a fixed torus model as inputs. It makes no general claim that the fixed group of an arbitrary torus automorphism is connected.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, formulas (2.1.3)–(2.1.5), Proposition 2.2.3 and the definition immediately following it.
