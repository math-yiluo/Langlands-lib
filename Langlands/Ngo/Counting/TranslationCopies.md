# Equivariant copies

Let $Y=X\times_k P$, let $F$ denote $|k|$-power Frobenius, and take the
automorphism $e$ of `TranslationModel` associated with $q:P\to G$.
For a base change $d:U\to\operatorname{Spec} k$ and a parameter $b:U\to P$
over $k$, the map `baseCopy` is the inclusion $j_0:X_U\to Y_U$ at $b$.
It is defined by the adjunction between composition with $d$ and pullback
along $d$. `baseCopy_apply` computes its effect on arbitrary tests over $U$.
When $P$ is finite étale, the projection $Y_U\to X_U$ is finite étale by
two pullback squares. Its section $j_0$ is a closed immersion by separation
and an open immersion by formal unramifiedness and local finite type.

Put $g=(F_Y\circ e)_U$ and $f=(F_X)_U\circ T_{q(b)}$, where $T$ denotes
left translation. `baseCopy_comm` proves $g\circ j_0=j_0\circ f$ by
projecting to both factors in the adjunction. Frobenius cancels the inverse
Frobenius on $P$. On $X$ the identity follows from naturality of Frobenius
and `SchemeAction.relativeTranslation_apply`.

`copy` transports $j_0$ by $(e^{-n})_U$ for $n\geq 0$. This preserves the
immersion properties and the equivariance since $e$ commutes with $F_Y$.
By `copy_proj` the second coordinate of the resulting $j_n$ is $F_P^n b$.
Conversely `copy_surj` transports any test point with this parameter back
by $(e^n)_U$. Cancellation of $F_P^n$ shows that the resulting point has
parameter $b$, so it factors through $j_0$ by projection to $X$.

If for each parameter $t$ over $U$ we choose $n(t)$ with $F_P^{n(t)}b=t$,
`copies_bijective` gives the bijection $(t,x)\mapsto j_{n(t)}(x)$ on tests
whose structure map to $U$ is an isomorphism. The second coordinate recovers
$t$, and cancelling the transport and projecting to $X$ recovers $x$.
This applies in particular to rational points over the algebraic closure,
where `transitive` provides the choices for a finite field extension.
