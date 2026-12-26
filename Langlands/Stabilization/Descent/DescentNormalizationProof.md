# Proof of cochain normalization

`Langlands.Stabilization.Descent.descentNormalization` proves
`DescentNormalizationStatement`, the cochain calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.7(4)–(7), pp. 890–891. Use the notation of the module
`DescentNormalization`. The proof is pure cochain algebra and follows the
order of the source: lift the relative boundary, correct the last term,
then correct the first cochain.

The trivial class condition gives a boundary in $E$. Since the degree
$-2$ term of $E$ is trivial, the boundary is determined by its degree $-1$
argument, and `lift_relative` takes a lift $x\in B$ of this argument under
the surjection $p_B$. Comparing the two components gives
$$
 k_Tg_T/d(x)\in\ker p_T,\qquad
 x\,\sigma(x)^{-1}j(b(\sigma))k_B(\sigma)g_B(\sigma)\in\ker p_B .
$$
By `splitC`, write the first element as $z\,d(w)$ with $z\in C$ and
$w\in\ker p_B$. Replace $x$ by $xw$. This keeps its projection and makes
the first quotient equal to $z$.

For this lift write $\delta$ for the second expression.
`last_delta` applies $d$ to it. The factor from $b$ disappears, and the
last cocycle equations for $k,g$ give $d(\delta(\sigma))=\sigma(z)/z$.
Stability of $C$ now allows `splitB` to be used on each $\delta(\sigma)$.
Choose a function of the value $y$ taking $y\in Zj(A_0)$ to an
$a\in A_0$ with $y/j(a)\in Z$, and taking other values to one.
The cochain $\delta$ is locally constant: $b,k_B,g_B$ are, and
$\sigma\mapsto\sigma(x)$ is because the action on $D$ is discrete.
Composing the chosen function with $\delta$ (`correction`) therefore gives
a locally constant cochain $a$ with values in $A_0$. Replace $b$ by
$b'=b/a$. By `change_delta` this divides $\delta$ by $j(a)$. Since
$j(A_0)\subseteq\ker p_B$, it keeps the projected representative and the
membership of $\delta$ in $\ker p_B$, and it puts the new $\delta$ in
$Z\cap\ker p_B$. The value $d(\delta(\sigma))=\sigma(z)/z$ is unchanged
because $d\circ j=1$.

The new defect is $\partial b/\partial a$ (`change_defect`), so stability
of $A_0$ puts it in $A_0$. Finally `defect_delta` expands the differential
of the new $\delta$. Since the degree $-2$ term of $D$ is trivial, the
middle cocycle equations of $k,g$ read
$\sigma(k_B(\tau))k_B(\sigma)=k_B(\sigma\tau)$ and similarly for $g$;
they cancel the contributions of $k,g$, and the terms involving $x$
telescope. The result is
$$
 j(\partial b'(\sigma,\tau))=\sigma(\delta(\tau))\,\delta(\sigma)/\delta(\sigma\tau),
$$
and stability of $Z$ places this element in $Z$, as required.
