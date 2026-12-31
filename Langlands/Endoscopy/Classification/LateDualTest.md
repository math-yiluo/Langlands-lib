# An auxiliary test against induction from the Siegel Levi

`LateDualTestStatement` gives a sufficient condition for the noninduction
step at the end of Arthur, *The Endoscopic Classification of Representations*,
Lemma 7.3.2, p. 406. In the one-block case the discreteness at an auxiliary
place in Proposition 7.2.1(iii)(a), p. 397, motivates the use of elliptic
tests on the tempered side of local duality.

Let $A$ be an [auxiliary place](LateGlobalization.md) with `Conditions`.
Write $X$ for the global tests, $M$ for the common Levi image, $T$ for the
standard evaluation and $L$ for restriction. `A.DualTest T L` supplies a
[swap](LocalSystem.md) with tempered source and a bijection between the
old and new occurrences. On a family $U$ of connected tests take the old
characters $a_j$ with the transported labels. Require linear independence
of the **distinct functions** $a_j$ on $U$. This allows two extensions to
have the same character on these tests.

There are maps $D$ from $U$ to full local tests and $b$ from there to $X$.
Assume $L(b(Df))=0$, the virtual evaluation at zero component on $Df$
equals $a_j(f)$ for each old occurrence, and $T(b(Df))$ equals the sum
of those virtual evaluations times a fixed nonzero scalar. This allows
for local normalization and the remaining places. These are conditions
on the given [duality data](LocalAubert.md) and test realization. The
criterion does not derive elliptic independence, the vanishing of constant
terms under duality, or the product identity from discreteness alone.

There is then a single $x$ with $L(x)=0$ and $T(x)\ne 0$. In particular,
$T(x)\ne\mu(L(x))$ simultaneously for every complex linear form $\mu$ on $M$.
