# A coinduced auxiliary torus for the z-pair construction

`Langlands.Endoscopy.TwistedTransferFactor.ZPairInductionStatement` constructs a closed extension of the dual inclusion from a homomorphism over a finite splitting field and a single surjectivity hypothesis on first cohomology. It supplies the auxiliary cocycle used in `ZPairLiftStatement` by coinduction.

## Finite quotient and the centre

Use the split extension, pinning subgroup and target section $p:E\to W$, $P\le E$, $q:B\to W$, $i:\ker p\to\ker q$, $c:W\to E$ and $s:W\to B$ of `ZPairLiftStatement`. Thus $P\to W$ is a quotient map and $s(p(z))$ induces the action of $z\in P$ on $i(\ker p)$. Let $\sigma:W\to\Gamma$ be a continuous surjection onto a discrete finite group acting continuously by automorphisms on an abelian topological group $C$. Suppose $j:C\to\ker q$ is continuous and injective, centralizes $i(\ker p)$ and intertwines the action through $\sigma$ with conjugation by $s$. The intended case has $C=Z(\widehat H_1)$ and $\Gamma$ a finite Galois group.

Put $K=\ker(\sigma p|_P)$. Assume a continuous homomorphism $\rho:K\to C$ with $j\rho=i$ on $P\cap\ker p$. This input involves only the subgroup lying over the kernel of $\sigma$. In particular there is no equivariance condition on $\rho$ away from $P\cap\ker p$.

## A single quotient for the cohomology condition

`InducedCentre.translation` acts on $V=C^\Gamma$ by $(t f)(a)=f(a\sigma(t))$. The inclusion $C\to V$ sends $v$ to $a\mapsto a\cdot v$. Each coset has a unique representative equal to $1$ at $1\in\Gamma$. In these coordinates the projection is
$$\pi(f)(a)=f(a)/(a\cdot f(1)).$$
`InducedCentre.normalized` is the subgroup of such representatives, with action given by translating and projecting. `InducedCentre.HasLift` requires surjectivity on continuous first cohomology for this projection. Under these hypotheses there exists a closed embedding $E\to B$ over $W$ restricting to $i$.

This is a variant of the auxiliary torus argument in KS Lemma 2.2.A. When $C$ is a complex torus with algebraic action, the product and the normalized subgroup are complex tori. Coinducing the map over the splitting field gives a route to the auxiliary cocycle. The existence of the homomorphism over that field and the arithmetic assertion about cohomology are separate from this implication.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23, the finite Galois quotient used in Lemma 2.2.A and the reduction to a quotient of auxiliary tori. The coinduced coordinates here are a derived construction.
