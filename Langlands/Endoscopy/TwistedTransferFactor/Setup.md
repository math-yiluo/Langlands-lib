# Torus representatives of twisted semisimple classes

`Langlands.Endoscopy.TwistedTransferFactor.TorusReductionStatement` states a geometric form of Kottwitz–Shelstad (KS) Lemma 3.2.A(1) at a pinned origin. Over an algebraically closed field of characteristic zero, let $P$ pin a connected reductive group $G$ with maximal torus $T$, and suppose $\operatorname{Int}(e)\theta$ preserves $P$. Then it preserves a Borel subgroup containing $T$. A point $p$ is $\theta$-semisimple exactly when $p=x^{-1}te\theta(x)$ for some $x\in G$ and $t\in T$. For strong $\theta$-regularity the corresponding criterion adds that the full twisted centralizer of $te$ is abelian.

## The geometric tests

In the [twisted space](../TwistedSpace.md) with $G$ acting on the left by multiplication and on the right by multiplication through $\theta$, conjugation by $x$ takes $p$ to $x^{-1}p\theta(x)$. The automorphism attached to $p$ is [adjointAt](../SimultaneousTransfer/AlgebraicOrbit.md), namely $\operatorname{Int}(p)\theta$. The two conventions give the same stabilizer, the group of fixed points of this automorphism.

`PreservesPair` tests whether this automorphism preserves a Borel subgroup and a maximal torus in it. The test uses isomorphisms of group schemes commuting with their inclusions. KS §1.1 identifies this property over the algebraic closure with quasi-semisimplicity in characteristic zero. `GeometricallyStrong` adds commutativity of the stabilizer on geometric points. This permits disconnected centralizers as in KS §3.3.

Over a ground field, `StronglyRegular` uses [TwistedSemisimple](../SimultaneousTransfer/Source.md), which performs the pair test after scalar extension, and applies the stabilizer test to the extended automorphism and point over the same algebraic closure. This definition does not require a choice of a smooth centralizer model.

## Relation to the pinned coordinates

The [split pinning](../../GroupScheme/Reductive/Pinning.md) records the base of the root datum. The Borel conclusion makes explicit the stable pair used in KS Lemma 3.2.A. The torus formula translates that lemma from the automorphism $\theta^*=\operatorname{Int}(e)\theta$ by the equality
\[
 (x^{-1}t\theta^*(x))e=x^{-1}te\theta(x).
\]
The strong criterion expresses invariance of commutativity under conjugacy of stabilizers. The statement concerns existence of representatives. The Weyl orbit of the representatives in the quotient torus is a separate assertion of KS Lemma 3.2.A(2).

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.1 pp. 13–14 on stable pairs, §3.2 p. 26 Lemma 3.2.A(1), §3.3 p. 28 on strongly θ-regular elements.
