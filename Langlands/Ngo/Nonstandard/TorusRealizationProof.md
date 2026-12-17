# Descent of integral character maps to field tori

`Langlands.Ngo.Nonstandard.torusRealization` proves
[`TorusRealizationStatement`](TorusRealization.md). The source of the
rational pullback and the prime condition is Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Definition 1.12.1 and §1.12.5, pp. 23–24
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The paragraph before Theorem 1.12.7 on p. 25 uses an isogeny of tori
obtained by twisting. This proof isolates the algebra over a field once
`CompatibleTori` supplies the Galois compatibility in the chosen coordinates.
The verification of that compatibility for regular centralizers is separate.

## Clearing denominators and descending

Let $i_A,i_B$ denote rationalization and write $\phi=\psi^*$ from the
rational character space of $B$ to that of $A$. By
[`denominator`](DenominatorProof.md), `GoodPrime` gives a common multiplier
$n$ with $p\nmid n$ and integral linear maps $l:X_B\to X_A$ and
$r:X_A\to X_B$ such that
$$
i_A l=n\phi i_B,\qquad i_B r=n\phi^{-1}i_A.
$$
Primality gives $\gcd(p,n)=1$.

For $\sigma$ in the absolute Galois group let $a,b$ be its actions in the
coordinates $e,d$ on the two lattices. In `exists_representative` the
rational square gives
$$
i_A l b=n\phi b_{\mathbf Q}i_B=n a_{\mathbf Q}\phi i_B=i_A a l.
$$
Injectivity of $i_A$ on the free lattice gives $l b=a l$. Consequently
$L=e l d^{-1}$ intertwines the canonical actions on the actual geometric
characters. In `exists_torusHom` we regard the two tori as groups of
multiplicative type and bundle $L$ as a morphism of finitely generated
discrete Galois modules. Fullness of the [absolute character
functor](../../GroupScheme/Torus/MultiplicativeTypeAbsoluteEquivalenceProof.md)
gives a preimage in the opposite category. Its underlying morphism
$f:T\to U$ over the field satisfies $f^*\chi=L\chi$, where pullback is
composition with the base change of $f$ to the separable closure. Evaluating
on $d(y)$ proves `RepresentsMultiple e d φ n f`.

Applying $\phi$ to both sides of the reverse square reduces it to the given
square at $\phi^{-1}(x)$. The same argument with $r$ therefore gives
$g:U\to T$ representing $n\phi^{-1}$.

## Computing the composites

In `comp_representatives` evaluate the formula for $f$ at the integral
character $d^{-1}g^*e(x)$. The formula for $g$ then gives
$$
i_A e^{-1} f^*g^* e(x)
 = n\phi\bigl(n\phi^{-1}i_A(x)\bigr)=n^2 i_A(x).
$$
Functoriality identifies the left side with the pullback for $g\circ f$
in rational coordinates. Additivity of base change and composition
identifies the right side with that for $n^2$ times the identity of $T$.
Since $i_A$ and $e^{-1}$ are injective and $e$ is onto, these pullbacks
agree on every geometric character. By
[`torusHom_ext`](TorusMultipleProof.md) the morphisms agree over the
field. Swapping the tori and using $\phi^{-1}$ gives the power identity
on $U$ as well.
