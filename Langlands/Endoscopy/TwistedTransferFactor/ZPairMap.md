# Closed embeddings and central parameters for maps of split extensions

`Langlands.Endoscopy.TwistedTransferFactor.ZPairMapStatement` gives the section criterion and the closed embedding assertion for the homomorphism in a z-pair in KS §2.2. It also characterizes the induced parameter by descent, independently of the source section.

## Coordinates and hypotheses

Let $p:E\to W$ and $q:B\to W$ be continuous homomorphisms with $E,B$ topological groups. Only a group structure and a topology on $W$ are needed. Fix a continuous homomorphic section $c$ of $p$ and a closed embedding of groups $i:\ker p\to B$ with $qi=1$. In KS the groups are $E=\mathcal H$, $W=W_F$, $B={}^LH_1$ and $i$ is the prescribed algebraic inclusion $\widehat H\hookrightarrow\widehat H_1$ followed by inclusion in the L-group. The formulation separates the argument on topological groups from the construction of those dual groups and maps.

`IsZPairMap` means that $\xi:E\to B$ is a continuous homomorphism over $W$ restricting to $i$. Its composite $d=\xi c$ is a continuous section of $q$ with the following property. Whenever $c(t)h=k c(t)$ for $h,k\in\ker p$, we have $d(t)i(h)=i(k)d(t)$. Conversely each such homomorphic section (`IsCompatibleSection`) comes from exactly one $\xi$. The statement gives a criterion for existence. The existence of a compatible section for endoscopic data is a separate problem.

Every such $\xi$ is a homeomorphism onto its closed image. If a continuous homomorphism $\pi:B\to A$ kills $i(\ker p)$, there is a unique continuous homomorphism $\rho:W\to A$ with $\rho p=\pi\xi$. Thus $\pi\xi c'$ gives the same parameter for every choice of section $c'$. Taking the natural map to $A={}^L Z_1$ gives the direction of the KS parameter for $\lambda_{H_1}$, before applying the Langlands correspondence for tori.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 p. 18 on coordinates from a splitting, §2.2 pp. 20–23, especially Lemma 2.2.A on p. 21 and its final paragraph and the character parameter on p. 23.
