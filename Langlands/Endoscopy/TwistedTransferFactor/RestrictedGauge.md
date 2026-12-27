# The positive system on the full set of restricted roots

`RestrictedGaugeStatement` gives a cocharacter of the fixed subgroup pairing with every restricted root to twice the height of its absolute lift. Thus the sign descends to a gauge on a finite Galois-stable set of nonzero characters closed under negation. The statement also identifies cocharacters of the fixed subgroup with fixed cocharacters and gives openness of the kernel of the Galois action on its characters when that subgroup is a torus.

## Restriction and signs

Let $X$ be a [splitting frame](SplittingPath.md) over a separable closure $K/F$. Write $S=\ker(\theta-1)$ and $j:S\to T$ for the [full fixed subgroup](FixedKernel.md) and its inclusion. `X.restriction` sends an absolute root index $i$ to $\pi(i)=j^*(\alpha_i)$ with $\alpha_i$ transported to $T_K$ by the frame. `X.restrictedSet` is the image of this map. It includes both $\beta$ and $2\beta$ when both occur.

The gauge from [ADataChangeLattice](../TransferFactor/ADataChangeLattice.md) chooses one element of each pair of opposite roots. `X.IsGauge` asks that $\pi(i)$ be positive exactly when $i$ is positive in the pinned base. The assertion about twice the height uses the sum of the positive coroots. Distinct lifts of the same character therefore have the same height.

## Origin

This is the sign and stability part of the restricted-root construction in Kottwitz–Shelstad, Theorem 3.1.1(1)–(2), phrased for the full subgroup and a supplied frame. It makes no assertion about a root system structure or about the fibres of $\pi$. Simple connectedness gives the torus condition by [PinnedFixedStatement](PinnedFixed.md). The open kernel permits continuous Galois cohomology with the finite root data.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.1 pp. 5–6, definition of restriction and Theorem 3.1.1(1)–(2).
