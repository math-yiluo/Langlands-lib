# Root indices for the comparison of χ-data

`NormIndicesStatement` gives two signed equivariant injections from subsets of the indivisible restricted roots into the character lattice of the original torus. Their multiplicities differ by the [exponent of the second factor](ChiOrbit.md). The second image agrees with the image obtained by applying the KS criterion for coming from $H$ on the full restricted set.

Start with a [splitting frame](RestrictedGauge.md) and geometric and dual points whose classes are Galois invariant modulo the twist. Use the [root values](RootFamily.md) $D$, so $n(x)$ is the value of the coroot norm at the dual point. Write $N(x)$ for the sum of absolute roots restricting to $x$.

On the common index set of indivisible roots, `gScale` gives the multiplicity $g$ in the coroot formula (1.3.9) for the restricted dual system. `hScale` gives $h$ after selecting the roots coming from $H$ and grouping a root and its double at the same index. The resulting rules are

| Type of $x$ | Condition | $g(x)$ | $h(x)$ | $g(x)-h(x)$ |
|---|---|---|---|---|
| R1 | $n(x)=1$ | 1 | 1 | 0 |
| R1 | $n(x)\ne 1$ | 1 | 0 | 1 |
| R2 | $n(x)=1$ | 2 | 2 | 0 |
| R2 | $n(x)=-1$ | 2 | 1 | 1 |
| R2 | otherwise | 2 | 0 | 2 |

In the fourth row $2x$ is of type R3, with $n(2x)=n(x)$ and $N(2x)=N(x)$. Thus the character selected by the [criterion for coming from $H$](FirstVariation.md) is $N(x)$. This explains the image identity, whose right side uses `gScale` on the full set, where it takes the value one on R3.

For either multiplicity $m$, `indexSupport` keeps just $m(x)>0$, and `indexImage` takes the image of that set under $f(x)=m(x)N(x)$. `SignedIndex` says that the source and image are Galois and negation stable and omit zero, that $m$ is invariant under both actions on the source, and that $f$ is equivariant and injective on its support. The two images are computed in a common lattice. Identifying them with the roots of particular group schemes requires further data.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 p. 16 (1.3.7)–(1.3.10) and §4.6 pp. 48–49 for the two systems and change (4.6.3).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, criterion for coming from H and types R1, R2 and R3.
