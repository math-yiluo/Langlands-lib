# Matrix data, z-pairs and characters over a local field

`GeometricDatumStatement` characterizes the two characters of a geometric datum by the matrix cocycle and the projected z-pair parameter. Switching between the prime and renormalized conventions inverts both characters and their combined multiplier. Changing the embedding in the z-pair multiplies this multiplier by the inverse restriction of the character of the unique central twist.

## Common input

Let $F$ be a nonarchimedean local field of characteristic zero. Fix [norm data](../SimultaneousTransfer/GeometricNorm.md) $N$ for $G,H$ and an [auxiliary extension](../SimultaneousTransfer/Auxiliary.md) $E$ of $H$ by $C$ with total group $J$. The source $G$ is connected reductive with twist of finite geometric outer order. The assumption that $J$ has simply connected derived group makes the exact sequence of $E$ a [z-extension](../../GroupScheme/ZExtension.md). `auxiliaryZExtension` keeps its maps, so that the character of the z-pair acts directly on $C(F)$.

`GeometricDatum N E` includes a matrix endoscopic datum for the local Weil group, a [dual chart](DualChart.md) on $N$, a chart of the source dual centre, and a [z-pair map](ZPairMatrix.md) for this extension. The target dual group is closed, and its section acts on the new centre through the Galois representation. Both characters use the same [torus correspondence](../TransferFactor/ToralRelativeStatements.md) with the projection of the actual local Weil group to the absolute Galois group. The splittings, realizations and correspondence are inputs. The correspondence is `TransferFactor.Toral.IsTorusCorrespondence`. Its pairing and orbit laws apply to tori and its naturality law applies to morphisms between tori.

## Multiplier

The [source character](Omega.md) is specified using the parameter $a$ and characterized equivalently by the cocycle of the endoscopic element. The [auxiliary character](Lambda.md) is evaluated with the same convention $n$. The combined quantity for $c\in C(F)$ and $x\in G(F)$ is
$$m_n(c,x)=\lambda_n(c)^{-1}\omega_n(x).$$
For a new embedding differing by the central cocycle $\nu$, let $\psi_n$ be its character on $J(F)$. The new value is $\psi_n(i(c))^{-1}m_n(c,x)$, where $i:C\to J$ is the kernel inclusion. This calculation identifies the character expression in [the transformation law](../Transfer/Conventions.md). It does not assert that a particular transfer factor satisfies that law.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§2.1–2.2 pp. 17–23 for the datum and the auxiliary parameter, §3.3 p. 27 for the charts, §5.1 pp. 52 and 55 for the character multipliers.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14 for the common normalization of the two character pairings.
