# Mixedness when the closed complement is finite over the base

The theorem `mixedFiniteComplement` proves
[`MixedFiniteComplementStatement`](MixedFiniteComplement.md) for bounded
constructible Weil complexes and a fixed embedding $\iota$. The key step
is to recover an upper weight bound on the closed complement from one on
its direct image.

## The bound and the criterion

Let $j:U\hookrightarrow X$ and $i:Z\hookrightarrow X$ be the complementary
open and closed immersions, and let $f:X\to Y$ be separated of finite type
with $f\circ i$ finite. Write
$$
A=R(f\circ j)_!j^*K,\qquad B=Rf_!K,\qquad C=R(f\circ i)_!i^*K.
$$
In `finiteComplementBound`, applying compact direct image to the
localization triangle and rotating gives
$$
B\longrightarrow C\longrightarrow A[1]\longrightarrow B[1].
$$
If $j^*K$ has upper bound $a$, compact direct image gives the same bound
for $A$. Since $H^r(A[1])=H^{r+1}(A)$, its bound is $a+1$ after shifting.
If $B$ has bound $b$, enlarge both bounds to $m=\max(a+1,b)$. Extension
closure at that fixed bound gives $m$ for $C$.

The finite map $f\circ i$ is proper, so $C\simeq R(f\circ i)_*i^*K$.
By [`finiteWeightDetection`](FiniteWeightDetectionProof.md), the upper
bound $m$ passes back to $i^*K$. Since $a\le m$, both $Rj_!j^*K$ and
$Ri_*i^*K$ have bound $m$. Localization on $X$ now gives this bound for
$K$. Conversely, any bound for $K$ passes to $j^*K$ and $Rf_!K$. Taking
the existential quantifier over bounds gives `mixedFiniteIff`.

## Duality

For the quasi-compact open immersion $j$, `openDualIso` transports the
adjunction for extension by zero to $Rj_!\dashv j^*$. Uniqueness of
right adjoints identifies $j^*$ with $j^!$, and the duality comparison
then gives $j^*D_XK\simeq D_Uj^*K$. This step is independent of $f$.

For proper $f$, apply `mixedFiniteIff` to $D_XK$. The open comparison
and $Rf_!D_XK\simeq Rf_*D_XK\simeq D_YRf_!K$ give the stated test
because [`WeilMixed`](WeilMixedProof.md) is invariant under isomorphisms.

The finite-complement argument refines the deduction following triangle
(2) in Deligne, *La conjecture de Weil. II*, §6.1.8, pp. 244–245. Here
the rotation also accounts for the explicit upper bound.
