# Witt covectors of a perfect field

Let \(k\) be a perfect field of characteristic \(p>0\), let \(W=W(k)\),
let \(L=\operatorname{Frac}(W)\), and write \(q:L\to L/W\) for the quotient
by the image of the structure map. Write \(\sigma\) for Witt Frobenius
and its extension to \(L\).

`Langlands.WittCovector.PerfectFieldCovectorStatement` asserts that there
is a \(W\)-linear equivalence \(e\) from the eventually zero Witt covectors
`EventuallyZero p k k` to \(L/W\) satisfying
\[
 e\bigl(\operatorname{ofStage}_n(\operatorname{stageScalar}_n(x))\bigr)
   =q(x/p^{n+1})\qquad(n\ge 0,\ x\in W).
\]
For **every** representative \(y\in L\) of \(e(z)\), the same equivalence gives
\[
 e(Fz)=q(\sigma y),\qquad e(Vz)=q(p\sigma^{-1}y).
\]

## Normalization and source

[Fontaine, *Groupes p-divisibles sur les corps locaux*](https://numdam.org/item/AST_1977__47-48__1_0/),
Astérisque 47–48 (1977), Chapter II, nos. 1.3–1.4 (printed pp. 73–74),
2.1 (p. 79), 2.2 (pp. 81–82) and 2.3 (p. 83). Take the perfect extension
in no. 2.3 to be \(k\) itself. The nilpotent tail over a field vanishes,
so the direct limit in no. 1.4 suffices.

Fontaine first uses \(L/pW\) and then divides by \(p\) to obtain \(L/W\).
In the expansion of no. 2.3, the covector with a single entry \(1\) at
index \(-n\) corresponds to \(p^{-n}\) modulo \(pW\), hence to \(p^{-n-1}\)
modulo \(W\). This covector comes from the unit at length \(n+1\).
Acting on the unit by \(x\) gives `stageScalar`, the truncation of
\(\sigma^{-n}x\) by the twist of no. 2.1. Linearity now gives the displayed
stage rule, including \(q(x/p)\) at length one. Division by \(p\) commutes
with both operators since \(\sigma\) fixes \(p\).
