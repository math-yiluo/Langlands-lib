# Proof of smooth interpolation

First construct an $A$-algebra retraction $r$ from the $I$-adic completion of $A$ to $A$. For each $n$, evaluate in $A/I^n$ and pass to $A/J^n$. These maps are compatible by the Cauchy property of representatives, so $J$-adic completeness gives $r$.

Formal smoothness lifts a map to $A/I$ into the $I$-adic completion. Since $I$ is finitely generated, the kernel of reduction from that completion is the extended ideal. The retraction sends this kernel into $I$, so composing with $r$ still lifts the prescribed map.

For the disc take $A=B[[t]]$ and let $e$ record the constant coefficient and both coefficientwise specializations. Its kernel is contained in $(t)$ and is finitely generated since $A$ is Noetherian. To realize the desired triple modulo $\ker e$, send each $s\in S$ to

$$z(s)+(1-b)\bigl(x(s)-p(z(s))\bigr)+b\bigl(y(s)-q(z(s))\bigr),$$

using constant series for elements of $B$ and extending coefficients from $K$ to $B$. The two corrections have constant coefficient zero. The hypotheses on $b$ give both specializations. Equality modulo $\ker e$ amounts to equality of the three restrictions, which proves the algebra homomorphism laws in the quotient. The smaller ideal lifting lemma now applies.
