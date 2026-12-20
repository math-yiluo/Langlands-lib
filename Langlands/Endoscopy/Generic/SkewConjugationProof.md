# Conjugators from two skew nilpotents

`skewConjugation` proves `SkewConjugationStatement`. Given a skew
nilpotent $e$ and $t\in F^\times$, we construct $g\in G$ satisfying
$\rho(g)e=(t^2e)\rho(g)$. By `skewTriple`, choose skew $h,f$ with $f$
nilpotent and

$$[e,f]=h,\qquad [h,e]=2e,\qquad [h,f]=-2f.$$

The proof adapts the adjoint exponential calculation of
`Langlands.Algebra.HarishChandra.NilpotentModuleExponential` to any
field $F$ of characteristic zero. The two commuting nilpotent operators
of left multiplication by $a$ and right multiplication by $-a$ add to
$\operatorname{ad}(a)$, so exponentiating acts by conjugation by
$\exp(a)$. All exponentials are finite sums. For skew nilpotent $a$,
induction gives $\sigma(a^k)b=b(-a)^k$. Summing gives
$\sigma(\exp a)b=b\exp(-a)$, so $\sigma(\exp a)b\exp a=b$.
Since $\exp(a)-1$ is nilpotent, the hypothesis on the image of $\rho$
gives a lift of $\exp a$ in $G$.

For $a=te$, the first two iterated brackets on $f$ are $th$ and
$-2t^2e$, and the third vanishes. Thus conjugation by $\exp(te)$ takes
$f$ to $f+th-t^2e$. Interchanging $e,f$ and negating $h$ gives the
corresponding formula for conjugation by $\exp(t^{-1}f)$ on $e$.
Its value is $e-t^{-1}h-t^{-2}f$. Multiplication by $-t^2$ gives
$f+th-t^2e$ again. If $u,v$ lift $\exp(te),\exp(t^{-1}f)$ respectively,
then $w_t=v^{-1}u$ satisfies $\rho(w_t)f=(-t^2e)\rho(w_t)$.
At $t=1$ this gives $\rho(w_1^{-1})e=-f\rho(w_1^{-1})$. Taking
$g=w_t w_1^{-1}$ cancels the two minus signs and gives the required
identity.
