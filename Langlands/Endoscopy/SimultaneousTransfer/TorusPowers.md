# Powers of geometric torus conjugators

To test which columns of the regular inversion problem in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.9, pp. 91–92, have a class of order dividing $n$, we derive a
criterion on geometric torus conjugators. Use a characteristic zero
field, a regular model at $p$ with full centralizer $Z$, and an enclosing
torus $j:Z\to T$.

`powerOrbit n` consists of rational points $q$ obtained by conjugating
$p$ by $t\in T(\bar F)$ such that for some $z\in Z(\bar F)$ we have
$j(z)t^n\in T(F)$. Given the class $a\in H^1(F,Z)$ represented by
$q$, `mem_powerOrbit_iff` proves that this condition is equivalent to
membership of $q$ in the [torus orbit](TorusConjugators.md) together
with $a^n=1$.

In fact, if the conjugator used for $a$ differs from $t$, it is still
in the torus, of the form $j(s)t$. This changes the compensating element
$z$ to $zs^{-n}$. Thus we may use a single conjugator $u$ for both
conditions. If $c$ is its cocycle in $Z$, then
$j(c_\sigma)=u\sigma(u)^{-1}$ and $a^n$ is represented by the pointwise
power $c^n$. The equation $c_\sigma^n=z^{-1}\sigma(z)$ maps to exactly
the Galois invariance of $j(z)u^n$. Injectivity of $j$ on geometric points
gives the reverse implication. The proof uses affine descent on the torus
to pass from invariance to rationality.
