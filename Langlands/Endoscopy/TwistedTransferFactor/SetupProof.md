# Proof of torus reduction for twisted semisimple classes

`Langlands.Endoscopy.TwistedTransferFactor.torusReduction` proves [TorusReductionStatement](Setup.md), the geometric form of Kottwitz–Shelstad (KS) Lemma 3.2.A(1) at a pinned origin, together with its criterion for strong θ-regularity.

## Hypotheses used

The statement fixes an algebraically closed field $K$ of characteristic zero, an affine group scheme $G$ over $K$, an automorphism $\theta$ of $G$, a [split pinning](../../GroupScheme/Reductive/Pinning.md) $P$ of $G$ with maximal torus $T$, an origin $e\in G(K)$ and an automorphism $a$ of the pinning $P$ whose underlying automorphism of $G$ is $\operatorname{Int}(e)\theta$. The pinning makes $G$ connected reductive (`SplitPinning.isConnectedReductive`); the square `SplitPinning.Iso.square` of $a$ says that $\operatorname{Int}(e)\theta$ restricts on $T$ to the torus automorphism $a_T$. The proof uses these data and algebraic closedness; the characteristic zero hypothesis is not used.

Write $A_p=\operatorname{Int}(p)\theta$, the automorphism `adjointAt θ p`, and $p^x=x^{-1}p\theta(x)$ for twisted conjugation. A subgroup $i\colon B\to G$ is preserved by an automorphism $\alpha$ of $G$ when $i\circ\beta=\alpha\circ i$ for some automorphism $\beta$ of $B$; this is the test inside `PreservesPair`.

## The Borel subgroup at the origin

The [negative Borel subgroup](../../GroupScheme/Reductive/PinnedGeometricBorel.md) $B^-$ of $P$ forms a Borel pair with $T$ (`isBorelPair_negativeBorelHom`). An isomorphism of pinnings induces an isomorphism of the negative Borels compatible with their inclusions (`negativeBorelIso_hom_comp` in [PinnedDynamicTransport](../../GroupScheme/Reductive/PinnedDynamicTransport.md)). Applied to $a$ this is the first conclusion of the statement. With the square for the torus, it shows that $A_e$ preserves both members of the pair $(B^-,T)$.

## Reduction for an arbitrary preserved pair

`torus_reduction_of_pair` proves the torus criterion for any Borel pair $(B,T)$ of a connected reductive group over an algebraically closed field such that $A_e$ preserves $B$ and $T$. The proof of the statement applies it to $(B^-,T)$.

**Transport.** `conj_adjointAt` is the identity
\[
 A_p\circ\operatorname{Int}(x)=\operatorname{Int}(x)\circ A_{p^x},
\]
a consequence of the multiplicativity of inner automorphisms. Hence if $A_p$ preserves a subgroup, then $A_{p^x}$ preserves its inverse image under $\operatorname{Int}(x)$ (`pull_preserves`), and `PreservesPair.conj` shows that the property `PreservesPair` is invariant under twisted conjugation.

**Necessity.** Suppose $A_p$ preserves a Borel pair $(B',T')$. [Conjugacy of Borel pairs](../../GroupScheme/Absolute/BorelPairConjugacyProof.md) gives $x\in G(K)$ with $\operatorname{Int}(x)$ carrying $(B,T)$ onto $(B',T')$, so $A_{p^x}$ preserves $(B,T)$. Since $A_{p^x}=\operatorname{Int}(n)\circ A_e$ for $n=p^xe^{-1}$, the inner automorphism $\operatorname{Int}(n)$ preserves both $B$ and $T$ (`diff_preserves`). Thus $n$ normalizes $T$ and stabilizes $B$; the [simple transitivity of the Weyl group on Borels containing $T$](../../GroupScheme/Absolute/WeylBorelSimplyTransitiveProof.md) puts $n$ in the centralizer of $T$, and the [self-centralization of a maximal torus](../../GroupScheme/Absolute/MaximalTorusCentralizerProof.md) gives $n=t\in T(K)$ (`pair_stabilizer`). Therefore $p=(te)^{x^{-1}}$.

**Sufficiency.** For $t\in T(K)$ one has $A_{te}=\operatorname{Int}(t)\circ A_e$. Conjugation by a point $y$ of a subgroup restricts to the inner automorphism $\operatorname{Int}(y)$ of that subgroup (`mul_preserves`). Since the inclusion of $T$ factors through $B$, this applies to $t$ as a point of $B$ and as a point of $T$, so $A_{te}$ preserves $(B,T)$. Transport then gives `PreservesPair θ` at every twisted conjugate $(te)^x$.

## Strong regularity

The stabilizer $Z_p=\{y\in G(K): p^y=p\}$ used in `GeometricallyStrong` satisfies $y\in Z_{p^x}$ exactly when $xyx^{-1}\in Z_p$. `commutative_conj` transports commutativity of $Z_p$ to $Z_{p^x}$ along this conjugation; the reverse implication applies it with $x^{-1}$. Combined with the torus criterion, this yields the stated description of `GeometricallyStrong θ p`: $p$ is a twisted conjugate of some $te$ whose full stabilizer is commutative. No connectedness of the stabilizer is assumed or used.

## Source

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.1 pp. 13–14, §3.2 p. 26 Lemma 3.2.A(1), §3.3 p. 28. The translation to the origin $e$ and the strong criterion are explained in [Setup](Setup.md). The proof above is the Library's argument through Borel pair conjugacy and the Weyl group, not a transcription of KS.
