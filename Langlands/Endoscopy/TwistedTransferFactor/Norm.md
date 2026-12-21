# Twisted norms on geometric classes and rational points

`Langlands.Endoscopy.TwistedTransferFactor.NormStatement` gives the class map of Kottwitz–Shelstad (KS) §3.3 in a fixed Weyl-compatible norm chart. Its geometric image is nonempty exactly for a semisimple target, depends only on the target class and, when nonempty, is a single twisted semisimple class. On the strongly $G$-regular locus the rational fiber is empty or is one stable twisted class with a strongly regular representative. The rational fiber depends only on the geometric class of the rational target point.

## Coordinates of the map

Use the [geometric norm chart](../SimultaneousTransfer/GeometricNorm.md) $N$ on connected reductive groups over an algebraically closed field of characteristic zero. Its pinned origin $e$ on the $G$ side gives $\theta^*=\operatorname{Int}(e)\theta$. On the $H$ side the origin $e'$ satisfies $\operatorname{Int}(e')\beta=1$. Thus this side is ordinary after translation by $e'$. The KS convention takes $\beta=1$ and $e'=1$.

Write $T,T_H$ for the pinned tori and $\xi:T\to T_H$ for the chart morphism inducing the quotient by $(1-\theta^*)T$ on geometric points. With inclusions suppressed, `classImage N γH` is
\[
  \{x^{-1}te\theta(x)\mid t\in T,\ x\in G,\ \exists y\in H,\ y^{-1}\xi(t)e'\beta(y)=\gamma_H\}.
\]
This presents $\mathcal A_{H/G}$ by the set of points in the image class. In KS (3.3.1) one passes from a $T_H$ representative to its image in the quotient torus and then lifts it to $T$. The displayed relation uses this same lift on both sides. `WeylCompatibility` requires that the action of each torus normalizer on the target lifts on this quotient to the action of a normalizer fixing $e$ under twisted conjugation. `GeometricNormStatement` states the class assertion including the exact domain, with semisimplicity in the sense of [Setup](Setup.md).

## Strong regularity and rational points

`StronglyGRegular` tests whether the geometric image contains a strongly $\theta$-regular element. The statement equates this test to strong regularity of any chosen element of the image. The full stabilizer enters here. For groups over $F$ the chart is taken over $\bar F$. The set `normFiber N γH` consists of the points of $G(F)$ whose scalar extensions belong to the geometric image. On the strong locus the stable twisted class through $p$ is precisely $\{q\in G(F):q=x^{-1}p\theta(x)\text{ for some }x\in G(\bar F)\}$, expressed by [geometricConjugate](../SimultaneousTransfer/Auxiliary.md). This is the rational convention on p. 29 of KS.

The statement is about a given quotient diagram. It does not assert the construction of that diagram from a dual embedding, independence under change of diagram or equivariance for the Galois action. It does not identify the two different notions of strong regularity in $G$ and $H$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–29, (3.2.1)–(3.2.2), Theorem 3.3.A and (3.3.1), the definition of strong G-regularity and the rational norm convention following Lemma 3.3.C.
