# Twisted torus centralizers and the Weyl stabilizer of a norm

`Langlands.Endoscopy.TwistedTransferFactor.StabilizerStatement` identifies the full twisted centralizer of a strongly regular pinned torus representative with the fixed torus points. It also gives the Weyl stabilizer argument of Kottwitz–Shelstad (KS) Lemma 3.3.C(2) for a compatible geometric norm chart.

## The full stabilizer

Work over an algebraically closed field $K$ of characteristic zero. Let $e\theta$ preserve a pinning of $G$ and let $a$ denote its action on the pinned torus $T$. For $t\in T(K)$ consider
\[
 C=\{x\in G(K)\mid x^{-1}te\theta(x)=te\}.
\]
The first assertion says that $C$ is commutative if and only if $C=T(K)^a$, with $T(K)$ included in $G(K)$ by the pinning. This is a statement on geometric points. The fixed subgroup may be disconnected. Since $te$ preserves a Borel pair by [torus reduction](Setup.md), the condition on $C$ is precisely strong twisted regularity here.

## The norm

Take the source and target tori $T,T_H$ of a [norm chart](../SimultaneousTransfer/GeometricNorm.md), and write $\xi:T\to T_H$ for its quotient map. Assume `WeylCompatibility`, so that the target normalizer acts on the quotient through source representatives fixing $e\theta$. The second assertion says that, for $t$ with commutative $C$, any $y\in N_H(T_H)(K)$ centralizing $\xi(t)$ lies in $T_H(K)$. Thus the stabilizer in the ordinary Weyl group of $H$ is trivial. In the chart with target origin $e'$ and twist $\beta$, the equality $\operatorname{Int}(e')\beta=1$ makes the ordinary centralizing condition equivalent to twisted stabilization of $\xi(t)e'$.

The second assertion isolates the normalizer calculation in the strong regularity argument. Identifying the entire target centralizer with $T_H(K)$ also requires the passage from the Weyl stabilizer to the full centralizer.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 pp. 28–29, the discussion of disconnected twisted centralizers before Lemma 3.3.C and the Weyl stabilizer argument in the proof of part (2). The first equivalence spells out the toral centralizer calculation used there.
