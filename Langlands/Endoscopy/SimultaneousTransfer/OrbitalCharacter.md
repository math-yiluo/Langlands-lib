# Changing the representative in a twisted orbital integral

`Langlands.Endoscopy.SimultaneousTransfer.orbitalCharacter` proves
[`OrbitalCharacterStatement`](Centralizer.md). Write $p^x=x^{-1}px$ for
`B.conj x p` and $O_H(p,f)$ for `orbital` with character $\omega$. The
formula for $O_H$ uses the convention of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, pp. 34–35,
before multiplication by the square root of the discriminant. The factor
law is assumed, as in I.2.1, p. 28 with $c_1=1$ and fixed auxiliary point
(source `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Let $H\le Z_G(p)$ and $J\le Z_G(p^g)$, with subgroup measures carried
one to the other by the given isomorphism $e(a)=g^{-1}ag$. Since the
character takes values in the abelian group $\mathbb C^\times$,
$\omega(e(a))=\omega(a)$. Surjectivity of $e$ thus gives
$J\le\ker\omega$ if and only if $H\le\ker\omega$.

Apply [`conjugateMeasure`](../../Analysis/Local/QuotientConjugateProof.md)
with $r=g^{-1}$. Compatibility with the same ambient Haar measure makes
$q(Hx)=Jg^{-1}x$ a measure-preserving homeomorphism between the two
quotients. When $H\le\ker\omega$, evaluate the target integrand at $q(Hx)$.
The right action identity $(p^g)^y=p^{gy}$ gives

$$
\omega(g^{-1}x) f\big((p^g)^{g^{-1}x}\big)
= \omega(g)^{-1}\omega(x) f(p^x).
$$

When $H\nleq\ker\omega$, both `weightedOrbit` functions are zero by
definition, so the same relation between the functions holds. Pulling back
by the measurable equivalence underlying $q$ with
`MeasurePreserving.integral_comp'` and applying `integral_const_mul` gives

$$O_J(p^g,f)=\omega(g)^{-1}O_H(p,f).$$

Both integral identities apply to the total Bochner integral. This argument
requires no integrability hypothesis and gives no convergence assertion.

For $z\in Z_G(p)$ the assumed law gives
$\Delta(p)=\Delta(p^z)=\omega(z)\Delta(p)$. If $\Delta(p)\ne 0$, cancellation
shows that $\omega$ kills the full centralizer. For arbitrary $\Delta(p)$,
multiplying the orbital identity by $\Delta(p^g)=\omega(g)\Delta(p)$ cancels
the two character values, giving
$\Delta(p^g)O_J(p^g,f)=\Delta(p)O_H(p,f)$.
