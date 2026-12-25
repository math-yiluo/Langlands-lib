# The cocycle and the prescribed twisting character

`MatrixParameter.parameter` proves `MatrixParameter.Statement`. This
derives the cocycle and restriction identities in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.5,
pp. 1235–1236, from the coset and lift hypotheses. Use the notation of
`MatrixParameter` and write $w(t)$ for the prescribed torus action.

Let $t,u$ lift the classes $f(w),f(v)$ respectively. Multiply the
corresponding elements in the endoscopic subgroup. If
$l_w l_v=e(a)l_{wv}$, then the product has inverse torus factor
$a^{-1}w(u)t$. Since $a$ belongs to the connected fixed torus, the
coset condition gives $f(wv)=f(w)\,w(f(v))$.

Conjugating the relation `EndoscopicDatum.conj` by $k$ and using
centrality of the datum's cocycle $c$ gives

$$
 e(s)\tau\, e(t)^{-1} l_w
   = c(w)e(t)^{-1}l_w e(s)\tau .
$$

Move the twist and lift past the torus factors and use
$l_w\tau=\tau l_w$. Cancellation gives

$$
 e\bigl(s\,t/\widehat\theta(t)\bigr)=c(w)e(w(s)).
$$

By `Compatible.centre`, $c(w)$ comes from the dual centre. Injectivity
of $e$ and projection modulo the centre give the compatibility equation
for the second component. A different lift of that component merely
introduces the central factor allowed in `Aligned`.

On the splitting kernel $w(s)=s$, so the last identity identifies the
matrix image of $t/\widehat\theta(t)$ with $c(w)$. By
`central_representative`, $f(w)$ therefore belongs to $\widehat U$.
The coboundary comparing $c$ with the ambient twisting cocycle is
trivial on this kernel because its defining central element comes
from the torus and $l_w$ acts trivially there. This gives the required
equality with the original twisting cocycle.
