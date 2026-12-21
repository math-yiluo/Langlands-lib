# Lifting the pinning action through a torus quotient

`Langlands.Endoscopy.TwistedTransferFactor.ZPairLiftStatement` gives the cohomological reduction in the existence argument for KS Lemma 2.2.A. A cocycle on the pinning stabilizer with values in an auxiliary torus, together with surjectivity on first cohomology for a quotient of that torus, yields a closed embedding of extensions with prescribed restriction to the kernel.

## The extension and the pinning

Use the setting of `ZPairMapStatement` with a splitting $c$ of $p:E\to W$ and a closed embedding $i:\ker p\to B$ above $1$ under $q:B\to W$. Suppose $P\le E$ projects to $W$ by a quotient map. Fix a continuous homomorphic section $s$ of $q$. Conjugation by $z\in P$ on $\ker p$ must correspond via $i$ to conjugation by $s(p(z))$. In KS, $P=\mathcal Z$ preserves the chosen pinning of $\widehat H$, and $s$ is the standard section of ${}^LH_1$. The given section $c$ need not land in $P$.

## The auxiliary torus

Let $\pi:V\to D$ be an equivariant continuous surjection of abelian groups with $W$-action and put $C=\ker\pi$. Assume `SurjectiveOnH1 W π`, meaning that any continuous cocycle $W\to D$ is the image of a continuous cocycle $W\to V$ up to a coboundary. Lean requires a topological group structure on $V$ and a continuous $W$-action there. Only a topology is required on $D$ beyond its algebraic structure and action.

Suppose $j:C\to B$ is a continuous homomorphism above $1$ with image centralizing $i(\ker p)$, with the $W$-action on $C$ realized by conjugation through $s$. Assume a continuous cocycle $u:P\to V$ for the action through $p$ whose restriction to $P\cap\ker p$ takes values in $C$ and agrees with $i$ after applying $j$. Then there exists a closed embedding $\xi:E\to B$ over $W$ extending $i$.

In KS the torus $V$ is the quotient of $Z(\widehat H_1)\times\widehat U$ by the antidiagonal copy of $Z(\widehat H)$. Here $C=Z(\widehat H_1)$ and $D=V/C$. The cocycle $u$ comes from the map of $\mathcal Z$ to ${}^LU$ followed by the map to ${}^LV$. This reduction takes the auxiliary cocycle and cohomological surjectivity as inputs. Constructing the former from the ambient dual group and proving the latter for Weil groups are separate steps.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 20–23, especially the pinning stabilizer on p. 20, Lemma 2.2.A on p. 21, and the auxiliary tori and cohomology sequence on pp. 22–23.
